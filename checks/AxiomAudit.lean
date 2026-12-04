import ProjectEpisteme
import Mathlib.CategoryTheory.Preadditive.Yoneda.Injective
import Lean.Util.CollectAxioms

/-!
Transitive axiom audit for the assembled library. Run it after building the root module:
`lake env lean -DwarningAsError=true checks/AxiomAudit.lean`.

The roots of the audit are

* every constant defined in a `ProjectEpisteme` module; and
* every declaration named by a verified ledger row. `checks/ledger-declarations.tsv` lists them,
  and `python3 checks/ledger.py --write` generates that file from `docs/ledger/`. A row marked
  `existing` may name a mathlib declaration that no declaration of the library uses, so the
  first set of roots does not reach it.

Every root may depend only on Lean's standard axioms `propext`, `Classical.choice` and
`Quot.sound`. A `sorry` appears as the axiom `sorryAx`, and a project `axiom` declaration appears
as itself, so both fail the audit. The `#guard_msgs` blocks in each module pin the same result
for individual source items; this audit also covers declarations without such a block.
-/

open Lean Elab Command

namespace AxiomAudit

/-- The axioms a root may depend on. -/
def allowed : Array Name := #[``propext, ``Classical.choice, ``Quot.sound]

/-- The primary and auxiliary declarations after each tab-separated source ID.
Empty lines and lines starting with `#` are skipped. -/
def ledgerRoots (text : String) : Except String (Array Name) := do
  let mut roots : Array Name := #[]
  for line in text.splitOn "\n" do
    if line.isEmpty || line.startsWith "#" then
      continue
    match line.splitOn "\t" with
    | _ :: primary :: auxiliary =>
      for name in primary :: auxiliary do
        let declaration := name.toName
        if name.isEmpty || declaration.isAnonymous || declaration.toString (escape := false) != name then
          throw s!"'{name}' is not a declaration name"
        roots := roots.push declaration
    | _ => throw s!"expected `ID<TAB>declaration`, found '{line}'"
  return roots

/-- The roots that do not exist, and the axioms outside `allowed` that a root depends on. -/
def violations (roots : Array Name) : CoreM (Array String) := do
  let env ← getEnv
  let mut found : Array String := #[]
  for root in roots do
    unless env.contains root do
      found := found.push s!"{root} does not exist"
      continue
    for axiomName in ← collectAxioms root do
      unless allowed.contains axiomName do
        found := found.push s!"{root} depends on disallowed axiom {axiomName}"
  return found

/-- Whether `name` is declared in a module below `root`. -/
def inModule (env : Environment) (root : Name) (name : Name) : Bool :=
  match env.getModuleIdxFor? name with
  | some idx => root.isPrefixOf env.allImportedModuleNames[idx.toNat]!
  | none => false

/-! ## Regression case

A declaration outside the library that only a ledger row names (issue #37). `native_decide`
makes it depend on an axiom outside the allowlist, so the audit must report it. -/

namespace Fixture

theorem nativeDecide : 2 + 2 = 4 := by native_decide

end Fixture

run_cmd do
  let env ← getEnv
  if inModule env `ProjectEpisteme `AxiomAudit.Fixture.nativeDecide then
    throwError "The regression case must lie outside the library"
  let roots ← IO.ofExcept <| ledgerRoots
    "# comment\n\
      ALGD-C9-FIXTURE-01\tCategoryTheory.yoneda\tAxiomAudit.Fixture.nativeDecide\n\
      ALGD-C9-FIXTURE-02\tAxiomAudit.Fixture.missing\n\
      ALGD-C9-FIXTURE-03\tCategoryTheory.yoneda\n"
  let found ← liftCoreM (violations roots)
  let reported := found.size == 2
    && found[0]!.startsWith "AxiomAudit.Fixture.nativeDecide depends on disallowed axiom "
    && found[1]! == "AxiomAudit.Fixture.missing does not exist"
  unless reported do
    throwError "The regression case gave {found}"

/-! ## The library and the ledgers -/

run_cmd do
  let env ← getEnv
  let mut project : Array Name := #[]
  let mut categoryCount : Nat := 0
  for (name, _) in env.constants do
    if inModule env `ProjectEpisteme name then
      project := project.push name
      if inModule env `ProjectEpisteme.Category name then
        categoryCount := categoryCount + 1
  unless project.size > 0 ∧ categoryCount > 0 do
    throwError "Audit found no project or Category-track declarations"
  let ledger ← IO.ofExcept (ledgerRoots (include_str "ledger-declarations.tsv"))
  if ledger.isEmpty then
    throwError "checks/ledger-declarations.tsv lists no declaration"
  let cited := ledger.foldl (init := (∅ : NameSet)) fun names name =>
    if inModule env `ProjectEpisteme name then names else names.insert name
  let found ← liftCoreM (violations (project ++ cited.toArray))
  unless found.isEmpty do
    throwError "{found.size} problem(s) in the axiom audit, starting with:\n\
      {"\n".intercalate (found.toList.take 20)}"
  logInfo m!"Axiom audit passed for {project.size} project declarations, including \
    {categoryCount} Category-track declarations, and for {cited.size} further declarations \
    that the ledgers name."

end AxiomAudit
