use veryl_simulator::ir::Ir;

pub fn assert_cc_comb_ready(ir: &Ir) {
    let dataflow = ir.dataflow.as_deref();
    #[cfg(veryl_cell_space)]
    // The cell space dispatches AOT-C only when every cell set has loaded.
    let dataflow = dataflow
        .filter(|space| space.sets.iter().all(|set| set.cell.get().is_some()))
        .and_then(|space| space.root_set());
    assert!(
        dataflow.is_some_and(|df| {
            !df.jit_only && !df.plan.cells.is_empty() && df.cell.get().is_some()
        }),
        "AOT-C combinational route absent or not loaded"
    );
}
