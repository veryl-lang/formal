//! Finite source graphs and hierarchy summaries compared with independent transitive
//! closure. Three-node graph enumeration and selected feedback/incomplete-effect
//! fixtures do not establish arbitrary graph size or general summary completeness.
//! Guarded comparisons exhaust six directed edges placed in neither branch
//! or one arm of a single two-state selector. Each arm has its own closure.

use veryl_analyzer::{Analyzer, AnalyzerError, Context, comb_loop_detect, ir};
use veryl_metadata::Metadata;
use veryl_parser::Parser;

fn analyze(source: &str, invalid: bool) -> (bool, bool) {
    let metadata = Metadata::create_default("prj").unwrap();
    let analyzer = Analyzer::new(&metadata);
    analyzer.clear();
    let parser = Parser::parse(source, &"").unwrap();
    let mut context = Context::default();
    let mut air = ir::Ir::default();
    let mut errors = analyzer.analyze_pass1("prj", &parser.veryl);
    errors.extend(Analyzer::analyze_post_pass1());
    errors.extend(analyzer.analyze_pass2(&parser.veryl, &mut context, Some(&mut air)));
    errors.extend(Analyzer::analyze_post_pass2(&air));
    if !invalid {
        assert!(
            errors.iter().all(|e| matches!(
                e,
                AnalyzerError::CombinationalLoop { .. } | AnalyzerError::UnassignVariable { .. }
            )),
            "unexpected graph fixture diagnostics: {errors:?}"
        );
    }
    let (errors, complete) = comb_loop_detect::check_with_completeness(&air);
    (
        errors
            .iter()
            .any(|e| matches!(e, AnalyzerError::CombinationalLoop { .. })),
        complete,
    )
}
fn cyclic(mask: usize) -> bool {
    let mut reach = [[false; 3]; 3];
    for (row, targets) in reach.iter_mut().enumerate() {
        for (column, edge) in targets.iter_mut().enumerate() {
            *edge = mask & (1 << (row * 3 + column)) != 0;
        }
    }
    for middle in 0..3 {
        for begin in 0..3 {
            for end in 0..3 {
                reach[begin][end] |= reach[begin][middle] && reach[middle][end];
            }
        }
    }
    (0..3).any(|i| reach[i][i])
}
fn source(mask: usize, hierarchical: bool) -> String {
    let mut source="module Top(data:input logic,result:output logic<3>){var v0:logic;var v1:logic;var v2:logic;".to_string();
    for row in 0..3 {
        let expression = std::iter::once("data".to_string())
            .chain(
                (0..3)
                    .filter(|&column| mask & (1 << (row * 3 + column)) != 0)
                    .map(|column| format!("v{column}")),
            )
            .collect::<Vec<_>>()
            .join("^");
        source += &if hierarchical {
            format!("inst u{row}:WireLeaf(i:({expression}),o:v{row});")
        } else {
            format!("assign v{row}={expression};")
        };
    }
    source +=
        "assign result={v2,v1,v0};}module WireLeaf(i:input logic,o:output logic){assign o=i;}";
    source
}
fn compare(hierarchical: bool) {
    for mask in 0..512 {
        assert_eq!(
            analyze(&source(mask, hierarchical), false),
            (cyclic(mask), true),
            "dependency graph outcome mismatch: mask={mask} hierarchy={hierarchical}"
        );
    }
}
#[test]
fn direct_three_node_graphs_match_transitive_closure() {
    compare(false);
}
#[test]
fn hierarchical_three_node_graphs_match_transitive_closure() {
    compare(true);
}

#[test]
fn child_summary_edges_match_feedback_probes() {
    for mask in 0..512 {
        for input in 0..3 {
            for output in 0..3 {
                let mut code="module Leaf(i0:input logic,i1:input logic,i2:input logic,o0:output logic,o1:output logic,o2:output logic){".to_string();
                for row in 0..3 {
                    let parts = (0..3)
                        .filter(|&column| mask & (1 << (row * 3 + column)) != 0)
                        .map(|column| format!("i{column}"))
                        .collect::<Vec<_>>();
                    let expression = if parts.is_empty() {
                        "1'b0".into()
                    } else {
                        parts.join("^")
                    };
                    code += &format!("assign o{row}={expression};");
                }
                code += "}module Top(data:input logic<3>,result:output logic<3>){var v0:logic;var v1:logic;var v2:logic;inst leaf:Leaf(";
                for column in 0..3 {
                    code += &format!(
                        "i{column}:{},",
                        if column == input {
                            format!("v{output}")
                        } else {
                            format!("data[{column}]")
                        }
                    );
                }
                code += "o0:v0,o1:v1,o2:v2);assign result={v2,v1,v0};}";
                assert_eq!(
                    analyze(&code, false),
                    (mask & (1 << (output * 3 + input)) != 0, true),
                    "dependency graph outcome mismatch: summary mask={mask} input={input} output={output}"
                );
            }
        }
    }
}

#[test]
fn incomplete_effect_does_not_claim_a_complete_negative() {
    for independent in [false, true] {
        let cycle = if independent {
            "var x:logic;var y:logic;assign x=y^1'b1;assign y=x^1'b1;assign witness=x;"
        } else {
            "assign witness=0;"
        };
        let code = format!(
            "module Top(n:input logic<32>,o:output logic,witness:output logic){{var a:logic;var b:logic;always_comb{{for _index in 0..n{{a=b;missing_function();b=a;}}o=b;}}{cycle}}}"
        );
        assert_eq!(
            analyze(&code, true),
            (independent, false),
            "dependency graph outcome mismatch: incomplete independent={independent}"
        );
    }
}

// Each ordered pair of distinct nodes may appear in neither branch, only the
// true branch, or only the false branch of one bit-valued selector. Diagonal
// edges are excluded so a cycle requires at least two compatible edges.
fn guarded_edge_masks(mut case: usize) -> (usize, usize) {
    let (mut yes, mut no) = (0, 0);
    for row in 0..3 {
        for column in 0..3 {
            if row == column {
                continue;
            }
            let edge = 1 << (row * 3 + column);
            match case % 3 {
                1 => yes |= edge,
                2 => no |= edge,
                _ => {}
            }
            case /= 3;
        }
    }
    (yes, no)
}

fn guarded_arm(mask: usize, input: &str) -> String {
    let terms = (0..3)
        .rev()
        .map(|row| {
            let mut terms = vec![format!("data[{row}]")];
            terms.extend(
                (0..3)
                    .filter(|&column| mask & (1 << (row * 3 + column)) != 0)
                    .map(|column| format!("{input}[{column}]")),
            );
            format!("({})", terms.join(" ^ "))
        })
        .collect::<Vec<_>>();
    format!("{{{}}}", terms.join(", "))
}

fn guarded_source(yes: usize, no: usize, hierarchy: bool) -> String {
    let input = if hierarchy { "i" } else { "state" };
    let yes = guarded_arm(yes, input);
    let no = guarded_arm(no, input);
    if hierarchy {
        format!(
            "module SelectLeaf(i: input logic<3>, data: input logic<3>, sel: input bit, y: output logic<3>) {{
                assign y = if sel ? {yes} : {no};
            }}
            module Top(sel: input bit, data: input logic<3>, o: output logic<3>) {{
                var state: logic<3>;
                inst leaf: SelectLeaf(i: state, data: data, sel: sel, y: state);
                assign o = state;
            }}"
        )
    } else {
        format!(
            "module Top(sel: input bit, data: input logic<3>, o: output logic<3>) {{
                var state: logic<3>;
                always_comb {{ state = if sel ? {yes} : {no}; o = state; }}
            }}"
        )
    }
}

fn compare_guarded_graph(hierarchy: bool) {
    let mut mixed_arm_cycles = 0;
    let mut realizable_cycles = 0;
    for case in 0..3usize.pow(6) {
        let (yes, no) = guarded_edge_masks(case);
        let realizable = cyclic(yes) || cyclic(no);
        realizable_cycles += usize::from(realizable);
        mixed_arm_cycles += usize::from(!realizable && cyclic(yes | no));
        assert_eq!(
            analyze(&guarded_source(yes, no, hierarchy), false),
            (realizable, true),
            "guarded dependency graph mismatch: true={yes} false={no} hierarchy={hierarchy}"
        );
    }
    assert_eq!((realizable_cycles, mixed_arm_cycles), (416, 204));
}

#[test]
fn guarded_graph_branches_match_separate_closures() {
    compare_guarded_graph(false);
}

#[test]
fn guarded_graph_summary_preserves_branch_exclusion() {
    compare_guarded_graph(true);
}

#[test]
fn guarded_graph_keeps_instance_choices_independent() {
    for left in 0..2 {
        for right in 0..2 {
            for feedback in [false, true] {
                let left_input = if feedback { "b" } else { "data" };
                let code = format!(
                    "module IfLeaf(i: input logic, sel: input bit, y: output logic<2>) {{
                        assign y = if sel ? {{i, 1'b0}} : {{1'b0, i}};
                    }}
                    module Top(sa: input bit, sb: input bit, data: input logic, out: output logic<2>) {{
                        var ya: logic<2>;
                        var yb: logic<2>;
                        var a: logic;
                        var b: logic;
                        inst left: IfLeaf(i: {left_input}, sel: sa, y: ya);
                        inst right: IfLeaf(i: a, sel: sb, y: yb);
                        assign a = ya[{left}];
                        assign b = yb[{right}];
                        assign out = {{a, b}};
                    }}"
                );
                // Enumerate external selector values, not compiler branch IDs.
                // Bit 1 is a <- b and bit 3 is b <- a in the oracle's matrix.
                let loop_choices = (0..4)
                    .filter(|&sel| {
                        let a_from_b = feedback && sel & 1 == left;
                        let b_from_a = (sel >> 1) & 1 == right;
                        cyclic((usize::from(a_from_b) << 1) | (usize::from(b_from_a) << 3))
                    })
                    .count();
                assert_eq!(loop_choices, usize::from(feedback));
                assert_eq!(
                    analyze(&code, false),
                    (loop_choices != 0, true),
                    "guarded instance graph mismatch: left={left} right={right} feedback={feedback}"
                );
            }
        }
    }
}
