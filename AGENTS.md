# Project Episteme contributor instructions

## Sources and scope

- Read the [README](README.md) and the [design](docs/Project_Episteme_Design.md) before working on a track. See the [Initial Plan](docs/Project_Episteme_Initial_Plan.md) for the Category track’s supplementary sources and the [Joyal–Street Roadmap](docs/Project_Episteme_Joyal_Street_Coherence_Roadmap.md) for the coherence proof plan.
- Record the edition, chapter, section, page, and original theorem number when available. Paraphrase the mathematical content and link to the source. Keep separate source IDs for CWM, alg-d.com, Joyal–Street, and Tôhoku. Multiple source items may point to the same Lean declaration.
- Verify the definitions, theorems, and representative examples in the main text of CWM first. Record each exercise’s source and statement in the ledger alongside the main text. Prove the exercises in a later phase. Report the counts of verified main-text items and cataloged exercises in the first progress report.
- Exception for the Category track: the CWM text is not available at item level, so alg-d.com Chapters 0–2 take CWM’s place as the main text to verify first. Report that track’s counts against the alg-d ledgers. Once CWM is cataloged item by item, map its items to the same Lean declarations and review their hypotheses separately. The other tracks keep the CWM-first order. See the [Category strategy](docs/Project_Episteme_Category_Strategy.md).
- Treat declarations found in public API documentation as candidates. Compare them with the source in the pinned mathlib revision, checking the hypotheses, direction, naturality, and universe levels. Record any differences and identify a bridging result, a change in hypotheses, or an unresolved prerequisite.

## Working in Lean

- Use the Lean toolchain and package revisions recorded in `lean-toolchain` and `lake-manifest.json`. Update dependencies as part of a change that explicitly addresses the dependency pins.
- Reuse mathlib types, type classes, and theorems. When the source uses a different formulation, consider a bridging lemma. Add definitions and proofs for obligations the existing declarations do not cover. Use the narrowest imports needed and consider contributing generally useful results to mathlib.
- Follow mathlib notation, including `X ⟶ Y`, `f ≫ g`, and `Cᵒᵖ`. Separate object and morphism universes when needed. Record relevant smallness assumptions, uses of choice or classical logic, and noncomputability. Distinguish natural isomorphism from definitional equality. Use Lean’s existing universe hierarchy and foundations.
- Check morphism direction and composition order with examples when working with braidings, permutation actions, duality, or complexes. Use the hypotheses each theorem needs, such as `Abelian`, the Grothendieck condition, left exactness, or enough injectives.
- Write every binder: `autoImplicit` and `relaxedAutoImplicit` are off in `lakefile.toml`. Do not use `set_option maxHeartbeats` or `set_option backward.*`; `checks/ForbiddenOptions.lean` enforces both, wherever spaces, line breaks, or comments separate `set_option` from the option name.
- Start each module under `ProjectEpisteme/` with the copyright header of the existing modules, followed by `module`. The generated root module and the files in `checks/` have no header.
- After adding a module, run `lake exe mk_all --lib ProjectEpisteme` to regenerate the root module, which imports every module.

## Verification and reporting

Check the changed modules with `lake env lean <file.lean>` while working. Run `lake build --wfail` before calling the work complete. Use `#print axioms` on key declarations and check their types and imports under the same pins. Verified results must be free of `sorry`, `admit`, and additional mathematical axioms, including a Grothendieck universe axiom.

For each verified item, record the corresponding Lean declaration and the review of its hypotheses and conclusion against the source. Identify candidates, unresolved prerequisites, and any verification that could not run. Report progress against the scope and the actual state of verification.

- A ledger row may be `existing`, `bridged`, or `new-proved` only when its Location cell gives the place in the source, its Statement cell paraphrases the source, its Lean cell begins with the fully qualified declaration, and its Review cell records the comparison with the source. A cell that holds only a placeholder such as `—` does not count. Text such as `via …` may follow the declaration. A `ProjectEpisteme` declaration's docstring must start with the row's ID in backticks. A declaration shared by several rows starts with all their IDs, separated by commas. After changing a ledger, run `python3 checks/ledger.py --write`. It regenerates the tables in `docs/algd-coverage.md` and the declaration list `checks/ledger-declarations.tsv`, which the Lean checks read.
- These rules hold for the ledgers of every source family: the alg-d ledgers in `docs/ledger/algd/`, and one ledger per source document for the families listed in `FAMILIES` of `checks/ledger.py`, such as `docs/ledger/js/JS86.md` with IDs `JS86-S<section>-<item>` and `docs/ledger/tohoku/TOHOKU.md` with IDs `TOHOKU-C<chapter>S<section>-<item>`. A ledger of another family may catalog a part of its source. Its header links the source and gives the SHA-256 of the file that was read and the date it was retrieved. The coverage report covers the alg-d ledgers only. To add a family, add it to `FAMILIES` and to `isSourceId` in `checks/LedgerDeclarations.lean`.
- The CI workflow runs on every pull request to `main` and on every push to `main`. Require these three jobs for merges into `main`:
  - **Ledger checks** tests and runs `checks/ledger.py`. It checks the ledgers against the source index, the coverage report, the Lean docstrings, and the Markdown links.
  - **Detect Lean changes** decides whether the Lean steps run.
  - **Lean build** runs `lake build --wfail`, `lake exe mk_all --check`, and `checks/run.sh`. That script runs the transitive axiom audit (allowlist: `propext`, `Classical.choice`, `Quot.sound`) of the library and of every declaration a verified ledger row names, the forbidden-option scan, and the ledger-declaration check. The last one checks that each named declaration exists and compares the ledger IDs with the docstrings of the compiled declarations.
- A pull request that changes no Lean source, check, Lake configuration, toolchain, manifest, or Lean workflow file skips the Lean steps. Pushes to `main` always run them.

## Run the checks locally

From the repository root, after fetching the Mathlib cache with `lake exe cache get`:

```sh
lake build --wfail ProjectEpisteme
lake exe mk_all --check --lib ProjectEpisteme
checks/run.sh
python3 -m unittest discover -s checks/tests
python3 checks/ledger.py
```

`checks/run.sh` compiles every `checks/*.lean` file with warnings as errors and with `autoImplicit` and `relaxedAutoImplicit` off, and prints one verdict per file. Pass specific files to run a subset, and set `JOBS` to change the parallelism. `checks/ledger.py` needs only Python 3.9 or newer and its standard library.
