use veryl_analyzer::{Analyzer, Context, ir as air};
use veryl_metadata::Metadata;
use veryl_parser::Parser;
#[path = "../../../../synthesizer/tests/tests/common/mod.rs"]
pub(super) mod cells;
#[path = "../../../../simulator/tests/tests/common/mod.rs"]
pub(super) mod routes;

pub(super) fn analyze_source(source: &str) -> air::Ir {
    let metadata = Metadata::create_default("prj").unwrap();
    let analyzer = Analyzer::new(&metadata);
    analyzer.clear();
    let parser = Parser::parse(source, &"").unwrap();
    let mut context = Context::default();
    let mut ir = air::Ir::default();
    let mut errors = analyzer.analyze_pass1("prj", &parser.veryl);
    errors.extend(Analyzer::analyze_post_pass1());
    errors.extend(analyzer.analyze_pass2(&parser.veryl, &mut context, Some(&mut ir)));
    errors.extend(Analyzer::analyze_post_pass2(&ir));
    assert!(
        errors.is_empty(),
        "sequential fixture diagnostics: {errors:?}"
    );
    ir
}

pub(super) struct Observed {
    pub(super) inner: std::sync::Arc<dyn veryl_simulator::backend::CompiledWhole>,
    pub(super) calls: std::sync::Arc<std::sync::atomic::AtomicUsize>,
}
impl Observed {
    fn record(
        &self,
        outcome: veryl_simulator::backend::DispatchOutcome,
    ) -> veryl_simulator::backend::DispatchOutcome {
        if matches!(outcome, veryl_simulator::backend::DispatchOutcome::Done) {
            self.calls
                .fetch_add(1, std::sync::atomic::Ordering::Relaxed);
        }
        outcome
    }
}
impl veryl_simulator::backend::CompiledWhole for Observed {
    fn try_dispatch(
        &self,
        ff: *const u8,
        comb: *mut u8,
        log: *mut u8,
    ) -> veryl_simulator::backend::DispatchOutcome {
        self.record(self.inner.try_dispatch(ff, comb, log))
    }
    fn try_dispatch_delta(
        &self,
        ff: *const u8,
        comb: *mut u8,
        log: *mut u8,
        delta: isize,
    ) -> veryl_simulator::backend::DispatchOutcome {
        self.record(self.inner.try_dispatch_delta(ff, comb, log, delta))
    }
    fn dataflow_marked(&self) -> bool {
        self.inner.dataflow_marked()
    }
    fn dataflow_ff_marked(&self) -> bool {
        self.inner.dataflow_ff_marked()
    }
}
