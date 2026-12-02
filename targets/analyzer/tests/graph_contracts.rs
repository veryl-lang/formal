//! Finite source-to-dependency-graph and summary contracts.
use std::fs;
use std::path::Path;
use veryl_formal_runner::{Contract, Mutation};
pub static NATIVE: [Contract; 7] = [
    Contract {
        name: "graph-guarded-instances",
        group: "dependency-graph",
        harness: "guarded_graph_keeps_instance_choices_independent",
        message: "guarded instance graph mismatch",
        covers: &[],
    },
    Contract {
        name: "graph-guarded-direct",
        group: "dependency-graph",
        harness: "guarded_graph_branches_match_separate_closures",
        message: "guarded dependency graph mismatch",
        covers: &[],
    },
    Contract {
        name: "graph-guarded-summary",
        group: "dependency-graph",
        harness: "guarded_graph_summary_preserves_branch_exclusion",
        message: "guarded dependency graph mismatch",
        covers: &[],
    },
    Contract {
        name: "graph-direct",
        group: "dependency-graph",
        harness: "direct_three_node_graphs_match_transitive_closure",
        message: "dependency graph outcome mismatch",
        covers: &[],
    },
    Contract {
        name: "graph-hierarchy",
        group: "dependency-graph",
        harness: "hierarchical_three_node_graphs_match_transitive_closure",
        message: "dependency graph outcome mismatch",
        covers: &[],
    },
    Contract {
        name: "graph-summary",
        group: "dependency-graph",
        harness: "child_summary_edges_match_feedback_probes",
        message: "dependency graph outcome mismatch",
        covers: &[],
    },
    Contract {
        name: "graph-incomplete",
        group: "dependency-graph",
        harness: "incomplete_effect_does_not_claim_a_complete_negative",
        message: "dependency graph outcome mismatch",
        covers: &[],
    },
];
pub fn catalog(_: bool) -> &'static [Contract] {
    &NATIVE
}
pub fn mutations(repo: &Path, selected: &[&'static Contract]) -> Vec<Mutation> {
    let path = "veryl/crates/analyzer/src/comb_loop_detect.rs";
    let original = fs::read_to_string(repo.join(path)).unwrap();
    let start = original.find("pub fn check_with_completeness(").unwrap();
    let end = start + original[start..].find("\n}").unwrap() + 2;
    let body = &original[start..end];
    assert_eq!(body.matches("check_inner(ir)").count(), 1);
    let mut result = Vec::new();
    for &contract in selected {
        let guard_mutation = match contract.name {
            "graph-guarded-instances" => Some((
                "graph-guarded-instances-alias-branch-identity",
                "branch: branches\n                    .get(&constraint.branch)\n                    .copied()\n                    .unwrap_or(constraint.branch),",
                "branch: constraint.branch,",
            )),
            "graph-guarded-direct" => Some((
                "graph-guarded-direct-allows-all-arms",
                "allowed: ArmSet::range(start, end),",
                "allowed: ArmSet::range(0, branch.arms),",
            )),
            "graph-guarded-summary" => Some((
                "graph-guarded-summary-drops-imported-condition",
                "allowed: constraint.allowed.clone(),",
                "allowed: ArmSet::range(0, constraint.branch.arms),",
            )),
            _ => None,
        };
        if let Some((name, old, new)) = guard_mutation {
            let path = "veryl/crates/analyzer/src/comb_loop_detect/ssa.rs";
            let original = fs::read_to_string(repo.join(path)).unwrap();
            assert_eq!(
                original.matches(old).count(),
                1,
                "guard mutation site changed"
            );
            result.push(Mutation {
                name,
                contract,
                path,
                source: original.replace(old, new),
            });
            continue;
        }
        let names = match contract.name {
            "graph-direct" => ["graph-direct-no-diagnostics", "graph-direct-incomplete"],
            "graph-hierarchy" => [
                "graph-hierarchy-no-diagnostics",
                "graph-hierarchy-incomplete",
            ],
            "graph-summary" => ["graph-summary-no-diagnostics", "graph-summary-incomplete"],
            "graph-incomplete" => [
                "graph-incomplete-no-diagnostics",
                "graph-incomplete-claimed-complete",
            ],
            _ => unreachable!(),
        };
        for (kind, name) in names.into_iter().enumerate() {
            let replacement = if kind == 0 {
                "{ let (_, complete)=check_inner(ir); (Vec::new(),complete) }"
            } else if contract.name == "graph-incomplete" {
                "{ let (errors,_)=check_inner(ir); (errors,true) }"
            } else {
                "{ let (errors,_)=check_inner(ir); (errors,false) }"
            };
            result.push(Mutation {
                name,
                contract,
                path,
                source: format!(
                    "{}{}{}",
                    &original[..start],
                    body.replace("check_inner(ir)", replacement),
                    &original[end..]
                ),
            });
        }
    }
    result
}
