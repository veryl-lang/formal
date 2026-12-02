//! Finite 65-bit FF histories with three ordered indexed part writes per edge.
//! IEEE 1800-2023 11.5.1 defines clipping and no writes for unknown indices.
//! Sections 4.6 and 10.4.2 define statement order and old-state RHS evaluation.
//! A missing RHS bit is X in four-state execution and zero in the two-state
//! route. Its destination still participates in the ordered update.
use super::four_state::{STATES, value};
use super::signed_array::known;
use super::{Backend, Simulator, analyze_state_config, check_commit};
use veryl_formal_semantics::logic4::Logic4;

const WIDTH: usize = 65;
const PATCH: usize = 8;
const RHS_MESSAGE: &str = "simulator selected RHS commit mismatch";
const MESSAGE: &str = "simulator selector history mismatch";
const SOURCE: &str = r#"
module Top(
    clk: input clock, rst: input reset,
    ia: input logic<16>, ib: input logic<16>, ic: input logic<16>,
    a: input logic<8>, b: input logic<8>,
    out: output logic<65>, previous: output logic<65>,
) {
    var q: logic<65>;
    var prev: logic<65>;
    always_ff {
        if_reset { q = 0; prev = 0; }
        else {
            q[ia+:8] = a;
            q[ib+:8] = b;
            q[ic+:8] = q[56+:8];
            prev = q;
        }
    }
    assign out = q;
    assign previous = prev;
}
"#;

#[derive(Clone, Copy, Debug)]
enum Index {
    Known(u16),
    Unknown(u16, usize, Logic4),
}

impl Index {
    fn bits(self) -> Vec<Logic4> {
        match self {
            Self::Known(start) => known(i128::from(start), 16),
            Self::Unknown(payload, bit, state) => {
                let mut bits = known(i128::from(payload), 16);
                bits[bit] = state;
                bits
            }
        }
    }

    fn read(self, snapshot: &[Logic4; WIDTH], missing: Logic4) -> [Logic4; PATCH] {
        std::array::from_fn(|bit| match self {
            Self::Known(start) => snapshot
                .get(usize::from(start) + bit)
                .copied()
                .unwrap_or(missing),
            Self::Unknown(..) => missing,
        })
    }

    fn apply(self, dest: &mut [Logic4; WIDTH], patch: &[Logic4]) {
        if let Self::Known(start) = self {
            for (bit, &state) in patch.iter().enumerate() {
                if let Some(cell) = dest.get_mut(usize::from(start) + bit) {
                    *cell = state;
                }
            }
        }
    }
}

fn compare(backend: Backend, four_state: bool, dynamic_rhs: bool) {
    use Index::{Known as K, Unknown as U};
    let schedule = [
        [K(56), K(62), K(0)],
        [K(65), K(56), K(60)],
        [K(58), K(u16::MAX), K(60)],
        [K(56), K(62), K(65)],
        [K(65), K(u16::MAX), K(65)],
        [K(57), K(0), K(61)],
    ];
    let unknown = [
        [U(0, 3, Logic4::X), K(57), K(60)],
        [K(56), U(56, 9, Logic4::Z), K(62)],
        [K(57), K(63), U(0, 15, Logic4::X)],
        [U(0, 0, Logic4::Z), U(63, 8, Logic4::X), K(56)],
        [K(56), K(57), K(59)],
    ];
    let states = if four_state {
        &STATES[..]
    } else {
        &STATES[..2]
    };
    let (source, message) = if dynamic_rhs {
        (
            SOURCE
                .replace(
                    "ic: input logic<16>,",
                    "ic: input logic<16>, src: input logic<16>,",
                )
                .replace("q[56+:8]", "q[src+:8]"),
            RHS_MESSAGE,
        )
    } else {
        (SOURCE.to_owned(), MESSAGE)
    };
    let missing = if four_state { Logic4::X } else { Logic4::Zero };
    for disable_ff_opt in [false, true] {
        let (ir, trace) = analyze_state_config(&source, backend, disable_ff_opt, four_state);
        let mut sim = Simulator::new(ir, None);
        sim.write_log_diag.enabled = true;
        let clock = sim.get_clock("clk").unwrap();
        let reset = sim.get_reset("rst").unwrap();
        let calls = trace.lock().unwrap().calls;
        sim.step_reset(&clock, &reset);
        check_commit(&sim, &trace, backend, calls);
        let mut state = [Logic4::Zero; WIDTH];
        let mut previous = state;
        let mut old_rhs_witnesses = 0;
        let mut invalid_with_update = 0;
        let mut rhs_witnesses = [false; 4];
        for (step, indices) in schedule
            .iter()
            .chain(unknown.iter().filter(|_| four_state))
            .cycle()
            .take(2 * (schedule.len() + if four_state { unknown.len() } else { 0 }))
            .enumerate()
        {
            let source_index = if dynamic_rhs {
                let index = match step % 6 {
                    1 => K(62),
                    2 => K(65),
                    3 if four_state => U(0, 9, Logic4::X),
                    4 if four_state => U(1, 0, Logic4::Z),
                    _ => K(56),
                };
                sim.set("src", value(&index.bits()));
                index
            } else {
                K(56)
            };
            let a: [Logic4; PATCH] =
                std::array::from_fn(|i| states[(i + i / 2 + step + 1) % states.len()]);
            let b: [Logic4; PATCH] =
                std::array::from_fn(|i| states[(i / 2 + step + 2) % states.len()]);
            for (port, idx) in ["ia", "ib", "ic"].into_iter().zip(indices) {
                sim.set(port, value(&idx.bits()));
            }
            sim.set("a", value(&a));
            sim.set("b", value(&b));
            assert_eq!(
                sim.get("out"),
                Some(value(&state)),
                "{message}: before edge"
            );
            assert_eq!(
                sim.get("previous"),
                Some(value(&previous)),
                "{message}: before edge previous"
            );

            previous = state;
            indices[0].apply(&mut state, &a);
            indices[1].apply(&mut state, &b);
            let before_rhs = state;
            let mut forwarded = state;
            indices[2].apply(&mut forwarded, &source_index.read(&state, missing));
            indices[2].apply(&mut state, &source_index.read(&previous, missing));
            if before_rhs != state {
                match source_index {
                    K(62) => {
                        if let K(start) = indices[2] {
                            // Require a changed destination bit specifically
                            // on the missing side of the partial read.
                            rhs_witnesses[0] |= (WIDTH - 62..PATCH).any(|bit| {
                                let dst = usize::from(start) + bit;
                                before_rhs.get(dst) != state.get(dst)
                            });
                        }
                    }
                    K(65) => rhs_witnesses[1] = true,
                    U(_, _, Logic4::X) => rhs_witnesses[2] = true,
                    U(_, _, Logic4::Z) => rhs_witnesses[3] = true,
                    _ => {}
                }
            }
            old_rhs_witnesses += usize::from(state != forwarded);
            invalid_with_update += usize::from(
                state != previous
                    && indices.iter().any(|idx| match idx {
                        K(start) => usize::from(*start) >= WIDTH,
                        U(..) => true,
                    }),
            );

            let calls = trace.lock().unwrap().calls;
            sim.step(&clock);
            assert_eq!(
                sim.get("out"),
                Some(value(&state)),
                "{message}: {backend:?} four_state={four_state} forced={disable_ff_opt} step={step} indices={indices:?} source={source_index:?}"
            );
            assert_eq!(
                sim.get("previous"),
                Some(value(&previous)),
                "{message}: old state step={step}"
            );
            check_commit(&sim, &trace, backend, calls);
        }
        assert!(old_rhs_witnesses > 0 && invalid_with_update > 0);
        if dynamic_rhs {
            let expected_witnesses = if four_state { 4 } else { 2 };
            assert!(rhs_witnesses[..expected_witnesses].iter().all(|&seen| seen));
        }
        assert!(sim.write_log_diag.total_entries > 0);
    }
}

#[test]
fn interpreter_selector_history() {
    compare(Backend::Interpret, true, false);
}

#[test]
fn cranelift_selector_history() {
    compare(Backend::Cranelift, true, false);
}

#[test]
fn aot_c_selector_history() {
    compare(Backend::Cc, false, false);
}

#[test]
fn interpreter_selected_rhs_commit() {
    compare(Backend::Interpret, true, true);
}

#[test]
fn cranelift_selected_rhs_commit() {
    compare(Backend::Cranelift, true, true);
}

#[test]
fn aot_c_selected_rhs_commit() {
    compare(Backend::Cc, false, true);
}
