import ProjectEpisteme
import Mathlib.CategoryTheory.Preadditive.Yoneda.Injective

/-!
Check the verified ledger rows against the compiled library. Run it after building the root
module: `lake env lean -DwarningAsError=true checks/LedgerDeclarations.lean`.

`checks/ledger-declarations.tsv` lists every ledger row whose status is `existing`, `bridged`, or
`new-proved`, with its primary declaration followed by its auxiliary declarations.
`python3 checks/ledger.py --write` generates that file from `docs/ledger/`, and
`python3 checks/ledger.py` fails when it is out of date. This check fails unless

* every listed declaration exists;
* the docstring of every primary declaration of a `ProjectEpisteme` module starts with the row's
  ID, alone or in a list of IDs in backticks separated by commas; and
* every ID that opens the docstring of a declaration of a `ProjectEpisteme` module belongs to a
  row with that primary declaration.

`checks/ledger.py` makes the last two comparisons on the source text, without Lean. Here they
are made on the docstrings the compiler attached to the declarations, so an ID written on a
declaration that is commented out does not count.

The rows come from the ledgers of every source family: the alg-d ledgers with IDs `ALGD-…`, and
the families that `checks/ledger.py` lists in `FAMILIES`, such as Joyal–Street with IDs
`JS86-…` and the Tôhoku paper with IDs `TOHOKU-…`. `isSourceId` recognises the IDs of the same
families in docstrings.
-/

open Lean Elab Command

namespace LedgerCheck

/-- The source ID, the declaration documented with that ID, and any supporting declarations. -/
structure Entry where
  id : String
  primary : Name
  auxiliary : List Name
  deriving DecidableEq

/-- Read a tab-separated ID, primary declaration and optional auxiliary declarations.
Empty lines and lines starting with `#` are skipped. -/
def parseEntries (text : String) : Except String (Array Entry) := do
  let mut entries : Array Entry := #[]
  for line in text.splitOn "\n" do
    if line.isEmpty || line.startsWith "#" then
      continue
    match line.splitOn "\t" with
    | id :: primary :: auxiliary =>
      let parseName (s : String) : Except String Name := do
        let name := s.toName
        if s.isEmpty || name.isAnonymous || name.toString (escape := false) != s then
          throw s!"'{s}' is not a declaration name"
        return name
      entries := entries.push ⟨id, ← parseName primary, ← auxiliary.mapM parseName⟩
    | _ => throw s!"expected `ID<TAB>declaration`, found '{line}'"
  return entries

/-- A character of a source ID such as `ALGD-C2-ISBELL-03`, `JS86-S4-04` or
`TOHOKU-C1S10-01`. -/
def isIdChar (c : Char) : Bool := c.isUpper || c.isDigit || c == '-'

/-- Whether `id` starts with the prefix of a source family that has ledgers: `ALGD-`,
`TOHOKU-`, or `JS` and the two digits of a year, as in `JS86-`. `checks/ledger.py` has the same
families in `SOURCE_ID`, and a family added there has to be added here. -/
def isSourceId (id : String) : Bool :=
  id.startsWith "ALGD-" || id.startsWith "TOHOKU-" ||
    match id.toList with
    | 'J' :: 'S' :: y₁ :: y₂ :: '-' :: _ => y₁.isDigit && y₂.isDigit
    | _ => false

/-- The source ID in backticks at the head of `text`, and the text after it. -/
def takeId : List Char → Option (String × List Char)
  | '`' :: text =>
    let id := String.ofList (text.takeWhile isIdChar)
    match text.dropWhile isIdChar with
    | '`' :: rest => if isSourceId id then some (id, rest) else none
    | _ => none
  | _ => none

/-- The source IDs that open a docstring: one ID in backticks, or several separated by commas.
An ID later in the text is a reference to another item, not a claim to be that item. -/
def leadingIds (doc : String) : List String :=
  go (doc.toList.dropWhile Char.isWhitespace) doc.length
where
  /-- `fuel` bounds the number of IDs by the length of the docstring. -/
  go (text : List Char) : Nat → List String
    | 0 => []
    | fuel + 1 =>
      match takeId text with
      | some (id, ',' :: rest) => id :: go (rest.dropWhile Char.isWhitespace) fuel
      | some (id, _) => [id]
      | none => []

/-- Whether `name` is declared in a module of the library. -/
def inProject (env : Environment) (name : Name) : Bool :=
  match env.getModuleIdxFor? name with
  | some idx => (`ProjectEpisteme).isPrefixOf env.allImportedModuleNames[idx.toNat]!
  | none => false

/-- The problems with the ledger rows `entries`. `scope` holds for the declarations whose
docstrings carry source IDs: those of the library, or the regression cases below. -/
def problems (env : Environment) (entries : Array Entry) (scope : Name → Bool) :
    IO (Array String) := do
  let mut found : Array String := #[]
  for ⟨id, name, auxiliary⟩ in entries do
    for cited in auxiliary do
      unless env.contains cited do
        found := found.push s!"{id} cites {cited}, which does not exist"
    if !env.contains name then
      found := found.push s!"{id} names {name}, which does not exist"
    else if scope name then
      let ids := match ← findDocString? env name with
        | some doc => leadingIds doc
        | none => []
      unless ids.contains id do
        found := found.push s!"{id} names {name}, whose docstring does not start with `{id}`"
  for (name, _) in env.constants do
    if scope name then
      if let some doc ← findDocString? env name then
        for id in leadingIds doc do
          unless entries.any (fun e => e.id == id && e.primary == name) do
            found := found.push
              s!"{name} has `{id}` in its docstring, but no verified ledger row {id} names it"
  return found.qsort (· < ·)

/-! ## Regression cases

The check runs on these declarations first. `commentedOut` is the case of issue #39: the ID is
on a declaration inside a comment, and the compiled declaration of the same name has no
docstring. -/

namespace Fixture

/- /-- `ALGD-C9-FIXTURE-01` (p.1). This declaration and its docstring are commented out. -/
theorem commentedOut : True := trivial -/
theorem commentedOut : True := trivial

/-- `ALGD-C9-FIXTURE-02`, `ALGD-C9-FIXTURE-03` (p.2). Two rows share this declaration. -/
theorem shared : True := trivial

/-- `ALGD-C9-FIXTURE-04` (p.3). No row names this declaration. -/
theorem unlisted : True := trivial

/-- Uses `ALGD-C9-FIXTURE-05`, which it names after other text. -/
theorem mentioned : True := trivial

/-- `JS99-S9-01` (p.4). A row of another source family names this declaration. -/
theorem otherFamily : True := trivial

/-- `JS99-S9-02` (p.5). No row names this declaration. -/
theorem otherFamilyUnlisted : True := trivial

/-- `ZZ99-S9-01` opens this docstring and is not the ID of a source family. -/
theorem unknownFamily : True := trivial

end Fixture

run_cmd do
  let entries : Array Entry := #[
    ⟨"ALGD-C9-FIXTURE-01", `LedgerCheck.Fixture.commentedOut, []⟩,
    ⟨"ALGD-C9-FIXTURE-02", `LedgerCheck.Fixture.shared,
      [`LedgerCheck.Fixture.mentioned, `LedgerCheck.Fixture.missingAux]⟩,
    ⟨"ALGD-C9-FIXTURE-03", `LedgerCheck.Fixture.shared, []⟩,
    ⟨"ALGD-C9-FIXTURE-05", `LedgerCheck.Fixture.mentioned, []⟩,
    ⟨"ALGD-C9-FIXTURE-06", `LedgerCheck.Fixture.missing, []⟩,
    ⟨"JS99-S9-01", `LedgerCheck.Fixture.otherFamily, []⟩,
    ⟨"JS99-S9-03", `LedgerCheck.Fixture.unknownFamily, []⟩]
  let expected : Array String := #[
    "ALGD-C9-FIXTURE-01 names LedgerCheck.Fixture.commentedOut, whose docstring does not start \
      with `ALGD-C9-FIXTURE-01`",
    "ALGD-C9-FIXTURE-02 cites LedgerCheck.Fixture.missingAux, which does not exist",
    "ALGD-C9-FIXTURE-05 names LedgerCheck.Fixture.mentioned, whose docstring does not start \
      with `ALGD-C9-FIXTURE-05`",
    "ALGD-C9-FIXTURE-06 names LedgerCheck.Fixture.missing, which does not exist",
    "JS99-S9-03 names LedgerCheck.Fixture.unknownFamily, whose docstring does not start with \
      `JS99-S9-03`",
    "LedgerCheck.Fixture.otherFamilyUnlisted has `JS99-S9-02` in its docstring, but no verified \
      ledger row JS99-S9-02 names it",
    "LedgerCheck.Fixture.unlisted has `ALGD-C9-FIXTURE-04` in its docstring, but no verified \
      ledger row ALGD-C9-FIXTURE-04 names it"]
  let found ← problems (← getEnv) entries (`LedgerCheck.Fixture).isPrefixOf
  unless found == expected do
    throwError "The regression cases gave\n{found}\ninstead of\n{expected}"
  unless parseEntries "# comment\n\nA-1\tFoo.bar\tFoo.baz\n" == .ok #[⟨"A-1", `Foo.bar, [`Foo.baz]⟩] do
    throwError "The regression case for the declaration list failed"
  unless (parseEntries "A-1 Foo.bar\n").toOption.isNone do
    throwError "A line without a tab was accepted"
  unless ["ALGD-C1-YONEDA-01", "JS86-S4-04", "JS91-S3-D01", "TOHOKU-C1S10-01",
      "TOHOKU-C2S2-D03"].all isSourceId do
    throwError "A source ID of a family with ledgers was not recognised"
  if ["ZZ99-S9-01", "JS-S1-01", "JSX6-S1-01", "ALGDX-1", "S86-S1-01", "TOHOKU57-C1S10-01",
      "TOHOKUX-1", "OHOKU-C1S10-01"].any isSourceId then
    throwError "A token that is not a source ID was recognised"

/-! ## The ledgers -/

run_cmd do
  let env ← getEnv
  let entries ← IO.ofExcept (parseEntries (include_str "ledger-declarations.tsv"))
  if entries.isEmpty then
    throwError "checks/ledger-declarations.tsv lists no declaration"
  let found ← problems env entries (inProject env)
  unless found.isEmpty do
    throwError "{found.size} ledger problem(s):\n{"\n".intercalate found.toList}"
  let project := (entries.filter fun e => inProject env e.primary).size
  logInfo m!"All primary and auxiliary declarations exist for {entries.size} rows. The {project} \
    rows with project primaries match their docstrings."

end LedgerCheck
