#[path = "../../cross_contracts.rs"]
mod contracts;
use std::path::PathBuf;
use veryl_formal_runner::{Mode, Options, Runner, USAGE};
fn main() {
    let mut options = Options::parse(std::env::args().skip(1)).unwrap_or_else(|e| {
        eprintln!("{e}\n{USAGE}");
        std::process::exit(2)
    });
    if options.help {
        println!("{USAGE}");
        return;
    }
    // Keep the former aggregate contract selector working for local replays.
    if options
        .contracts
        .iter()
        .any(|name| name == "sequential-cross")
    {
        options.contracts.retain(|name| name != "sequential-cross");
        options
            .contracts
            .extend(contracts::FF_CALLS.map(String::from));
    }
    let mut selected = options
        .select("emitter", contracts::catalog(false))
        .unwrap_or_else(|e| {
            eprintln!("{e}");
            std::process::exit(2)
        });
    if options.list {
        for c in selected {
            println!("emitter\t{}\t{}\t{}", c.group, c.name, c.harness);
        }
        return;
    }
    let package = PathBuf::from(env!("CARGO_MANIFEST_DIR"));
    let repo = package.ancestors().nth(3).unwrap();
    let runner = Runner {
        target: "emitter",
        repo,
        manifest: &package.join("Cargo.toml"),
        files: &[
            "Cargo.toml",
            "Cargo.lock",
            "README.md",
            "LICENSE-MIT",
            "LICENSE-APACHE",
        ],
        directories: &["veryl", "targets", "semantics", "support"],
    };
    selected.sort_by_key(|c| !contracts::FF_CALLS.contains(&c.name));
    let mutations = if options.mode == Mode::Positive {
        Vec::new()
    } else {
        contracts::mutations(repo, &selected)
    };
    runner.run_native_tests(
        "veryl-emitter-contract-tests",
        |contract| {
            if contracts::FF_CALLS.contains(&contract.name) {
                "sequential_calls"
            } else {
                "contracts"
            }
        },
        options.mode,
        &selected,
        &mutations,
    );
}
