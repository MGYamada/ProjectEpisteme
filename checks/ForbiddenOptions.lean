/-! Check that no source file of the library or of the checks raises the heartbeat limit or sets
a `backward` compatibility option. The contributor instructions forbid both. Run it from the
repository root with `lake env lean --run checks/ForbiddenOptions.lean`.

The check reads a file as Lean does, up to the option name. Comments, including docstrings, are
skipped. `set_option` may be separated from the name by spaces, line breaks and comments, and
the name may be written with `«»`. The content of a string literal is read like code, so an
option set through a quoted command is found as well.

The examples in `cases` run before the files are read. This script is the only file that may
contain the forbidden text, and it is not scanned. -/

/-- Whether the contributor instructions forbid setting the option `name`. -/
private def isForbidden (name : String) : Bool :=
  name == "maxHeartbeats" || name.startsWith "backward."

/-- A character that continues an identifier. Every non-ASCII character except `«` and `»`
counts, which covers the letters Lean accepts. -/
private def isIdChar (c : Char) : Bool :=
  c.isAlphanum || c == '_' || c == '\'' || c == '!' || c == '?' ||
    (c.toNat > 127 && c != '«' && c != '»')

/-- `text` with every comment replaced by spaces. Line breaks are kept, so positions and line
numbers do not change. A block comment nests, and a docstring is a block comment. Inside a string
literal the two comment markers do not start a comment. -/
private partial def blankComments (text : Array Char) : Array Char :=
  code 0 text
where
  peek (i : Nat) : Char := text.getD i ' '
  blank (out : Array Char) (i : Nat) : Array Char :=
    if peek i == '\n' then out else out.setIfInBounds i ' '
  code (i : Nat) (out : Array Char) : Array Char :=
    if i ≥ text.size then out
    else if peek i == '-' && peek (i + 1) == '-' then line i out
    else if peek i == '/' && peek (i + 1) == '-' then block (i + 2) 1 (blank (blank out i) (i + 1))
    else if peek i == '"' then string (i + 1) out
    else if peek i == '\'' && peek (i + 1) == '"' && peek (i + 2) == '\'' then code (i + 3) out
    else if peek i == 'r' && (i == 0 || !isIdChar (peek (i - 1))) then
      -- A raw string `r"…"` or `r#"…"#` has no escapes.
      let hashes := countHashes (i + 1) 0
      if peek (i + 1 + hashes) == '"' then rawString (i + 2 + hashes) hashes out
      else code (i + 1) out
    else code (i + 1) out
  line (i : Nat) (out : Array Char) : Array Char :=
    if i ≥ text.size || peek i == '\n' then code i out else line (i + 1) (blank out i)
  block (i depth : Nat) (out : Array Char) : Array Char :=
    if i ≥ text.size then out
    else if depth == 0 then code i out
    else if peek i == '/' && peek (i + 1) == '-' then
      block (i + 2) (depth + 1) (blank (blank out i) (i + 1))
    else if peek i == '-' && peek (i + 1) == '/' then
      block (i + 2) (depth - 1) (blank (blank out i) (i + 1))
    else block (i + 1) depth (blank out i)
  string (i : Nat) (out : Array Char) : Array Char :=
    if i ≥ text.size then out
    else if peek i == '\\' then string (i + 2) out
    else if peek i == '"' then code (i + 1) out
    else string (i + 1) out
  countHashes (i count : Nat) : Nat :=
    if peek i == '#' && i < text.size then countHashes (i + 1) (count + 1) else count
  rawString (i hashes : Nat) (out : Array Char) : Array Char :=
    if i ≥ text.size then out
    else if peek i == '"' && countHashes (i + 1) 0 ≥ hashes then code (i + 1 + hashes) out
    else rawString (i + 1) hashes out

/-- The identifier that starts at position `i`, with its `«»` removed. -/
private partial def readName (text : Array Char) (i : Nat) (name : String := "") : String :=
  let c := text.getD i ' '
  if c == '«' then quoted (i + 1) name
  else if c == '.' && !name.isEmpty &&
      (isIdChar (text.getD (i + 1) ' ') || text.getD (i + 1) ' ' == '«') then
    readName text (i + 1) (name.push '.')
  else if isIdChar c then readName text (i + 1) (name.push c)
  else name
where
  quoted (j : Nat) (name : String) : String :=
    if j ≥ text.size then name
    else if text.getD j ' ' == '»' then readName text (j + 1) name
    else quoted (j + 1) (name.push (text.getD j ' '))

/-- The forbidden options that `source` sets, each with the line of its `set_option`. -/
private def forbiddenIn (source : String) : List (Nat × String) := Id.run do
  let text := blankComments source.toList.toArray
  let keyword := "set_option".toList.toArray
  let mut found : List (Nat × String) := []
  let mut line := 1
  for i in [0:text.size] do
    if text.getD i ' ' == '\n' then
      line := line + 1
    let isKeyword := (text.extract i (i + keyword.size) == keyword)
      && (i == 0 || !isIdChar (text.getD (i - 1) ' '))
      && !isIdChar (text.getD (i + keyword.size) ' ')
    if isKeyword then
      let mut j := i + keyword.size
      while j < text.size && (text.getD j ' ').isWhitespace do
        j := j + 1
      let name := readName text j
      if isForbidden name then
        found := (line, name) :: found
  return found.reverse

/-- Sources with the forbidden options they set. The first is the example of issue #38. -/
private def cases : List (String × List (Nat × String)) := [
  ("set_option  maxHeartbeats 300000 in\nexample : True := by trivial\n", [(1, "maxHeartbeats")]),
  ("set_option maxHeartbeats 400000", [(1, "maxHeartbeats")]),
  ("set_option\tmaxHeartbeats 400000", [(1, "maxHeartbeats")]),
  ("theorem t : True := by\n  set_option\n    backward.isDefEq.lazyWhnfCore true in\n  trivial",
    [(2, "backward.isDefEq.lazyWhnfCore")]),
  ("set_option /- why -/ maxHeartbeats 1", [(1, "maxHeartbeats")]),
  ("set_option -- why\n  maxHeartbeats 1", [(1, "maxHeartbeats")]),
  ("set_option /-- doc -/\n\n  backward.proofsInPublic true", [(1, "backward.proofsInPublic")]),
  ("set_option «maxHeartbeats» 1", [(1, "maxHeartbeats")]),
  ("set_option «backward».synthInstance.canonInstances false",
    [(1, "backward.synthInstance.canonInstances")]),
  ("example := 1\nset_option maxHeartbeats 1\n\nset_option backward.x true",
    [(2, "maxHeartbeats"), (4, "backward.x")]),
  -- Comments set nothing.
  ("-- set_option maxHeartbeats 1\n", []),
  ("/- set_option maxHeartbeats 1\n /- nested -/ set_option backward.x true -/\n", []),
  ("/-- Do not use `set_option maxHeartbeats`. -/\ntheorem t : True := trivial", []),
  ("/- a /- b -/ c -/ set_option maxHeartbeats 2", [(1, "maxHeartbeats")]),
  -- Other options and other identifiers are allowed.
  ("set_option maxRecDepth 1000 in\nset_option autoImplicit false", []),
  ("set_option maxHeartbeatsFoo 1\nset_option backwardCompat true", []),
  ("my_set_option maxHeartbeats 1\nset_option_maxHeartbeats", []),
  ("def maxHeartbeats := 1\ndef backward.x := 2", []),
  -- A comment marker in a literal does not hide what follows it.
  ("def s := \"/-\"\nset_option maxHeartbeats 1", [(2, "maxHeartbeats")]),
  ("def s := \"a\\\"--\"\nset_option maxHeartbeats 1", [(2, "maxHeartbeats")]),
  ("def c := '\"'\n-- \"\nset_option backward.x true", [(3, "backward.x")]),
  ("def r := r\"\\\"\nset_option maxHeartbeats 1 -- \"", [(2, "maxHeartbeats")]),
  ("def r := r#\"\"/-\"#\nset_option maxHeartbeats 1", [(2, "maxHeartbeats")]),
  -- The content of a string literal is read like code.
  ("def s := \"set_option maxHeartbeats 1\"", [(1, "maxHeartbeats")])]

private def scan (path : System.FilePath) : IO (Array String) := do
  let found := forbiddenIn (← IO.FS.readFile path)
  return (found.map fun (line, name) => s!"{path}:{line}: set_option {name}").toArray

def main : IO Unit := do
  for (source, expected) in cases do
    let found := forbiddenIn source
    unless found == expected do
      throw (IO.userError s!"The check is broken: in {repr source} it found {found} instead of \
        {expected}")
  let mut found : Array String := #[]
  let mut files : Nat := 0
  for root in ["ProjectEpisteme", "checks"] do
    for path in ← (root : System.FilePath).walkDir do
      if path.extension == some "lean" && path.fileName != some "ForbiddenOptions.lean" then
        files := files + 1
        found := found ++ (← scan path)
  if (← System.FilePath.pathExists "ProjectEpisteme.lean") then
    files := files + 1
    found := found ++ (← scan "ProjectEpisteme.lean")
  if files == 0 then
    throw (IO.userError "No source file was found; run the check from the repository root")
  unless found.isEmpty do
    throw (IO.userError ("Forbidden options:\n" ++ "\n".intercalate found.toList))
  IO.println s!"No forbidden option in {files} files."
