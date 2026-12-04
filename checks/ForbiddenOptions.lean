/-! Check that no source file of the library or of the checks raises the heartbeat limit or sets
a `backward` compatibility option. The contributor instructions forbid both. Run it from the
repository root with `lake env lean --run checks/ForbiddenOptions.lean`.

The check reads a file as Lean does, up to the option name. Comments, including docstrings, are
skipped. `set_option` may be separated from the name by spaces, line breaks and comments, and
the name may be written with `«»`. The content of a string literal is read like code, so an
option set through a quoted command is found as well.

A comment marker starts no comment inside a string literal, a character literal or a name in
`«»`. In an interpolated string, the term between `{` and `}` is code again, with literals and
comments of its own. Lean's grammar decides whether a literal is interpolated: `"{"` is an
ordinary literal after `def s :=` and opens a term after `s!`. The check does not know the
grammar, so from the first `{` of a literal it follows both readings, and it skips a character
only if every reading has it in a comment. It may therefore report an option that stands in a
comment after such a literal, and it skips nothing that Lean reads as code.

From a `set_option` that is left, the name is read the way Lean reads it there: past the spaces,
line breaks and comments that follow the keyword. Those comments are read on their own, because
a comment between the keyword and the name is left in place when another reading has it inside
a string literal. The keyword and its name are so read in one reading.

Where a token starts is decided by Lean's table of tokens, which a file can extend, and the
check does not know it. `#eval` is a token, so `#evalset_option` holds the keyword, and so does
`1set_option`, while `xset_option` is a name. The check takes a `set_option` for the end of a
longer name only if the characters before it that a name may contain begin with a letter, at
the start of the source or after a space or a line break, where a token certainly starts.
Otherwise it counts the keyword. Likewise a `'`, or the `r` of a raw string literal, after a
character that a name may contain either continues a name or starts a literal, as in
`#eval'a'`, and the check follows both readings.

The examples in `cases` run before the files are read. This script is the only file that may
contain the forbidden text, and it is not scanned. -/

/-- Whether the contributor instructions forbid setting the option `name`. -/
private def isForbidden (name : String) : Bool :=
  name == "maxHeartbeats" || name.startsWith "backward."

/-- A character that continues an identifier. This is the test of Lean's own tokenizer: `α` and
`₁` continue a name, and `⟨`, `∧` and `«` do not. -/
private def isIdChar (c : Char) : Bool :=
  Lean.isIdRest c

/-- Whether the `set_option` at position `i` certainly is the end of a longer name: the
characters before it that continue an identifier begin with a letter, at the start of the text
or after a space or a line break. After anything else they may end a token of another kind, as
in `#evalset_option`, and with a digit or a `'` in front they may be a literal, as in
`1set_option` and `'a'set_option`. -/
private def endsName (text : Array Char) (i : Nat) : Bool := Id.run do
  let mut start := i
  while start > 0 && isIdChar (text.getD (start - 1) ' ') do
    start := start - 1
  return start < i && Lean.isIdFirst (text.getD start ' ') &&
    (start == 0 || (text.getD (start - 1) ' ').isWhitespace)

/-- How a string literal is read. `undecided` holds up to its first `{`, where the readings
part: in a `plain` literal `{` is a character, and in an `interpolated` one it opens a term. -/
private inductive Literal where
  | undecided
  | plain
  | interpolated
  deriving BEq

/-- What a position of a source is inside of. A reading of the source up to a position is a
stack of these, the innermost first, since the term of an interpolation holds literals and
comments of its own. The empty stack is the code outside all of them. -/
private inductive Scope where
  /-- The term of an interpolation, with the number of `{` that are open inside it. -/
  | term (braces : Nat)
  | lineComment
  /-- A block comment, with the number of block comments that are open. A docstring is a block
  comment. -/
  | blockComment (depth : Nat)
  | string (literal : Literal)
  /-- A raw string `r"…"` or `r#"…"#`, with its number of `#`. It has no escapes. -/
  | rawString (hashes : Nat)
  /-- A name `«…»`. -/
  | quotedName
  /-- The `count` characters that finish a token, such as the `a'` of `'a'` and the second
  character of a comment marker. `comment` says whether the token is part of a comment. -/
  | rest (count : Nat) (comment : Bool)
  deriving BEq

/-- The number of `#` from position `i` on. -/
private partial def countHashes (text : Array Char) (i : Nat) (count : Nat := 0) : Nat :=
  if i < text.size && text.getD i ' ' == '#' then countHashes text (i + 1) (count + 1) else count

/-- Read the character at position `i`, which is inside `stack`. The result says whether the
character is part of a comment, and gives the stack at position `i + 1`. It gives two stacks at
the first `{` of a string literal, one for each reading of the literal. -/
private def step (text : Array Char) (i : Nat) (stack : List Scope) : Bool × List (List Scope) :=
  let peek (k : Nat) : Char := text.getD (i + k) ' '
  let c := peek 0
  let rest (count : Nat) (comment : Bool) (stack : List Scope) : List Scope :=
    if count == 0 then stack else .rest count comment :: stack
  match stack with
  | .rest count comment :: outer => (comment, [rest (count - 1) comment outer])
  | .lineComment :: outer => if c == '\n' then (false, [outer]) else (true, [stack])
  | .blockComment depth :: outer =>
    if c == '/' && peek 1 == '-' then (true, [rest 1 true (.blockComment (depth + 1) :: outer)])
    else if c == '-' && peek 1 == '/' then
      (true, [rest 1 true (if depth ≤ 1 then outer else .blockComment (depth - 1) :: outer)])
    else (true, [stack])
  | .string literal :: outer =>
    if c == '\\' then (false, [rest 1 false stack])
    else if c == '"' then (false, [outer])
    else if c == '{' then
      match literal with
      | .plain => (false, [stack])
      | .interpolated => (false, [.term 0 :: stack])
      | .undecided =>
        (false, [.string .plain :: outer, .term 0 :: .string .interpolated :: outer])
    else (false, [stack])
  | .rawString hashes :: outer =>
    if c == '"' && countHashes text (i + 1) ≥ hashes then (false, [rest hashes false outer])
    else (false, [stack])
  | .quotedName :: outer => (false, [if c == '»' then outer else stack])
  | _ =>
    -- Code, at the top level or in the term of an interpolation. Where a token starts, a `'` or
    -- an `r` can start a literal. After a character of a name it can also continue the name, and
    -- so can an `r` after the `.` of a dotted name or the backquote of a name literal. Both
    -- readings are followed then.
    let before := if i == 0 then ' ' else text.getD (i - 1) ' '
    if c == '-' && peek 1 == '-' then (true, [.lineComment :: stack])
    else if c == '/' && peek 1 == '-' then (true, [rest 1 true (.blockComment 1 :: stack)])
    else if c == '"' then (false, [.string .undecided :: stack])
    else if c == '«' then (false, [.quotedName :: stack])
    else if c == '\'' then
      -- A character literal `'a'`, `'\n'`, `'\x41'` or `'\u0041'` ends at its second `'`, and
      -- `''` starts none.
      let close :=
        if peek 1 != '\\' then 2 else if peek 2 == 'x' then 5 else if peek 2 == 'u' then 7 else 3
      let literal := rest close false stack
      if peek 1 == '\'' || peek close != '\'' then (false, [stack])
      else if isIdChar before then (false, [literal, stack])
      else (false, [literal])
    else if c == 'r' then
      let hashes := countHashes text (i + 1)
      let literal := rest (1 + hashes) false (.rawString hashes :: stack)
      if peek (1 + hashes) != '"' then (false, [stack])
      else if isIdChar before || before == '.' || before == '`' then (false, [literal, stack])
      else (false, [literal])
    else match stack with
      | .term braces :: outer =>
        if c == '{' then (false, [.term (braces + 1) :: outer])
        else if c == '}' then (false, [if braces == 0 then outer else .term (braces - 1) :: outer])
        else (false, [stack])
      | _ => (false, [stack])

/-- The most readings of a source that are followed at once. Valid Lean stays far below it. -/
private def maxReadings : Nat := 64

/-- `text` with every comment replaced by spaces. Line breaks are kept, so positions and line
numbers do not change. A block comment nests, and a docstring is a block comment. The two
comment markers start no comment inside a string literal, a character literal or a name in
`«»`, and they do start one inside the term of an interpolated string.

A string literal with a `{` has two readings, as the module docstring explains, and a character
is replaced only if it is part of a comment in every reading. A source with more than
`maxReadings` readings keeps its remaining characters, so nothing in the rest is skipped. -/
private def blankComments (text : Array Char) : Array Char := Id.run do
  let mut out := text
  let mut readings : Array (List Scope) := #[[]]
  for i in [0:text.size] do
    let mut comment := true
    let mut next : Array (List Scope) := #[]
    for stack in readings do
      let (inComment, stacks) := step text i stack
      comment := comment && inComment
      for after in stacks do
        unless next.contains after do
          next := next.push after
    if comment && text.getD i ' ' != '\n' then
      out := out.setIfInBounds i ' '
    if next.size > maxReadings then
      return out
    readings := next
  return out

/-- Where the code goes on from position `i`, which is in code: the first position after the
spaces, line breaks and comments that stand there. `stack` is the comment that position `i` is
inside, and it is empty in code. -/
private partial def skipComments (text : Array Char) (i : Nat) (stack : List Scope := []) : Nat :=
  if i ≥ text.size then i
  else if stack.isEmpty && (text.getD i ' ').isWhitespace then skipComments text (i + 1)
  else match step text i stack with
    | (inComment, [after]) =>
      -- A line comment ends at a line break, which is not part of it.
      if inComment || !stack.isEmpty then skipComments text (i + 1) after else i
    | _ => i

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

/-- The forbidden options that `source` sets, each with the line of its `set_option`.

A `set_option` counts unless every reading has it in a comment, so it is looked for in the text
of `blankComments`, and unless it certainly is the end of a longer name. Its name is read from
`source` itself, past the comments after the keyword: a reading that has the keyword in a string
literal has those comments in the string, and `blankComments` leaves them in place. -/
private def forbiddenIn (source : String) : List (Nat × String) := Id.run do
  let code := source.toList.toArray
  let text := blankComments code
  let keyword := "set_option".toList.toArray
  let mut found : List (Nat × String) := []
  let mut line := 1
  for i in [0:text.size] do
    if text.getD i ' ' == '\n' then
      line := line + 1
    let isKeyword := (text.extract i (i + keyword.size) == keyword)
      && !isIdChar (text.getD (i + keyword.size) ' ')
      && !endsName text i
    if isKeyword then
      let name := readName code (skipComments code (i + keyword.size))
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
  ("def c := '\\\"'\ndef s := \"/-\"\nset_option maxHeartbeats 1", [(3, "maxHeartbeats")]),
  ("macro \"say \" ident s:str : command => `(#eval $s)\nsay x'\"'/-\"\n\
    set_option maxHeartbeats 1", [(3, "maxHeartbeats")]),
  ("def «/-» := 1\nset_option maxHeartbeats 1", [(2, "maxHeartbeats")]),
  ("def «a\"b» := 1\ndef s := \"/-\"\nset_option backward.x true", [(3, "backward.x")]),
  -- The content of a string literal is read like code.
  ("def s := \"set_option maxHeartbeats 1\"", [(1, "maxHeartbeats")]),
  -- The term of an interpolated string holds literals of its own. This is the example of
  -- issue #66.
  ("module\ndef label : String := s!\"{\"prefix /-\"}\"\nset_option maxHeartbeats 400000 in\n\
    example : True := True.intro\n", [(3, "maxHeartbeats")]),
  ("def s := s!\"{s!\"{\"/-\"}\"}\"\nset_option maxHeartbeats 1", [(2, "maxHeartbeats")]),
  ("def s := s!\"{({ fst := \"x\", snd := \"/-\" } : String × String).2}\"\n\
    set_option backward.x true", [(2, "backward.x")]),
  ("def s := s!\"\\{{'}'}{\"/-\"}\"\nset_option maxHeartbeats 1", [(2, "maxHeartbeats")]),
  ("def s := s!\"{1 /- } -/ + 2}{r#\"}\"/-\"#}\"\nset_option maxHeartbeats 1",
    [(2, "maxHeartbeats")]),
  -- A comment after an interpolated string is a comment in both readings of the literal.
  ("def s := s!\"{1}{\"a\"}\" -- set_option maxHeartbeats 1\n/- set_option backward.x true -/", []),
  -- An ordinary literal with `{` opens no term, so the literal after it is read as one.
  ("def a := \"{\"\ndef b := \"/-\"\nset_option maxHeartbeats 1", [(3, "maxHeartbeats")]),
  -- Read as the start of an interpolation, the same literal makes a string of this comment, so
  -- the option is reported.
  ("def a := \"{\" -- set_option maxHeartbeats 1", [(1, "maxHeartbeats")]),
  -- After such a literal, a comment between the keyword and the name is a comment in one
  -- reading only and stays in place. The name is read past it. The first is the example of the
  -- review of pull request 72.
  ("def a := \"{\"\nset_option /- why -/ maxHeartbeats 400000", [(2, "maxHeartbeats")]),
  ("def a := \"{\"\nset_option -- why\n  /- a /- b -/ -/ backward.x true", [(2, "backward.x")]),
  -- A quoted command is read the same way.
  ("def s := \"set_option /- why -/ maxHeartbeats 1\"", [(1, "maxHeartbeats")]),
  -- The keyword and the name are read in one reading. Here the ordinary literal has the keyword
  -- in a comment and the interpolated one has the name in a comment, so nothing is set.
  ("def a := \"{\" -- \" set_option /-\nmaxHeartbeats 1 -/", []),
  -- The keyword starts a token after a symbol, after a literal and after a token that ends in
  -- a letter, such as `#eval`. Lean accepts each of these sources.
  ("example : Nat × Nat := ⟨set_option maxHeartbeats 400000 in 1, 2⟩", [(1, "maxHeartbeats")]),
  ("#eval true ∧set_option maxHeartbeats 400000 in true", [(1, "maxHeartbeats")]),
  ("example : Bool := !set_option maxHeartbeats 400000 in true", [(1, "maxHeartbeats")]),
  ("#evalset_option maxHeartbeats 400000 in 1", [(1, "maxHeartbeats")]),
  ("#eval 1set_option maxHeartbeats 400000 in\nexample : True := trivial", [(1, "maxHeartbeats")]),
  ("#eval 0xFset_option maxHeartbeats 400000 in\nexample : True := trivial",
    [(1, "maxHeartbeats")]),
  ("#eval 'a'set_option maxHeartbeats 400000 in\nexample : True := trivial",
    [(1, "maxHeartbeats")]),
  -- After a space, the letters before the keyword start a name, and the name goes on.
  ("def maxHeartbeats := 1\ndef x'set_option (n : Nat) := n\n#eval x'set_option maxHeartbeats",
    []),
  -- A `'` or an `r` starts a literal after a symbol and after a token that ends in a letter.
  ("example : Char × Char := ⟨'\"', 'a'⟩\ndef s := \"/-\"\nset_option maxHeartbeats 400000 in\n\
    example : True := trivial", [(3, "maxHeartbeats")]),
  ("#eval'\"'\ndef s := \"/-\"\nset_option maxHeartbeats 400000 in\nexample : True := trivial",
    [(3, "maxHeartbeats")]),
  ("#evalr\"\\\"\ndef s := \"/-\"\nset_option maxHeartbeats 400000 in\nexample : True := trivial",
    [(3, "maxHeartbeats")]),
  -- After the `.` of a dotted name and after the backquote of a name literal, `r` is a name
  -- and the literal after it is an ordinary one.
  ("macro \"say \" ident s:str : command => `(#eval $s)\nsay x.r\"\\\"/-\"\n\
    set_option maxHeartbeats 400000 in\nexample : True := trivial", [(3, "maxHeartbeats")]),
  ("macro \"tag \" name s:str : command => `(#eval $s)\ntag `r\"\\\"/-\"\n\
    set_option maxHeartbeats 400000 in\nexample : True := trivial", [(3, "maxHeartbeats")]),
  -- More readings than `maxReadings`: the rest is kept, and the scan ends.
  (String.join (List.replicate 40 "\"{") ++ "\nset_option maxHeartbeats 1",
    [(2, "maxHeartbeats")]),
  (String.join (List.replicate 40 "\"{") ++ "\nset_option /- why -/ maxHeartbeats 1",
    [(2, "maxHeartbeats")])]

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
