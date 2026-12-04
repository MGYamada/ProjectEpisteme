"""Check the ledgers against the source index, the coverage report, and the Lean library.

    python3 checks/ledger.py           # check; exit status 1 if anything is wrong
    python3 checks/ledger.py --write   # regenerate the generated files, then check

`--write` regenerates the marked blocks of `docs/algd-coverage.md` and the declaration list
`checks/ledger-declarations.tsv`, which the Lean checks `checks/LedgerDeclarations.lean` and
`checks/AxiomAudit.lean` read. The check mode fails if either is out of date.

The alg-d ledgers are in `docs/ledger/algd/`. The ledgers of the other source families are in
the directories listed in `FAMILIES`, one ledger per source document, for example
`docs/ledger/js/JS86.md` for Joyal–Street 1986.

The checks of the alg-d ledgers follow `docs/Project_Episteme_Category_Strategy.md`, section 6:

* every ledger has an item table, the table with the header row `COLUMNS`. From that row to
  the next heading, every line of a table is a row, however its first cell is written, and so
  is a line that continues the table without a `|` in front. A table line elsewhere is a row
  when its first cell starts like an ID. So no row leaves the checks through the way its ID
  cell is written;
* every ledger row has nine cells, a well-formed and unique ID, and a known kind and status. A
  row with another number of cells is reported with its line, and the checks that read the
  rows of every ledger (docstrings and generated files) are skipped until it is repaired;
* the numbered rows cover 1..max exactly, and the header counts match the rows;
* the header's date, pages, hash, numbering and `定義.` count match the active revision of the
  PDF in `docs/algd-source-index.md`, and the header's `Source` links the PDF at the URL that
  the index links. The index keeps a row for every revision, and the active one is the row with
  the latest printed date, wherever it stands in the table. Two rows of one PDF are reported
  when they share a printed date, since neither is the later one, or a hash, since they are one
  file;
* a ledger `C<k>-<SLUG>.md` belongs to Chapter k and uses IDs `ALGD-C<k>-<SLUG>-…`, and a
  ledger `SUP-<SLUG>.md` belongs to the index's Supplementary section and uses IDs
  `ALGD-SUP-<SLUG>-…`. Supplementary ledgers are reported separately and do not count toward
  the chapter totals;
* every verified row (`existing`, `bridged`, `new-proved`) has a location cell, a statement
  cell and a review cell with text, and a Lean cell that starts with a fully qualified
  declaration. A cell without a letter or a digit, such as `—`, has no text. Every
  `unreviewed` row names no declaration;
* every source ID in a Lean docstring belongs to a verified row naming that declaration, and
  every verified row naming a `ProjectEpisteme` declaration has its ID in that docstring. A
  docstring starts with one ID, or with several IDs separated by commas when rows share the
  declaration (for example a result that a later PDF restates). This check reads the Lean
  sources as text and skips comments. It finds the namespace of a declaration by Lean's scope
  rules, so `end A.B` closes two scopes. `checks/LedgerDeclarations.lean` repeats the check on
  the docstrings of the compiled declarations;
* the coverage report counts verified main-text items without the exercises;
* relative links and their heading anchors in the Markdown files resolve.

A ledger of another family `<STEM>.md` has the title `# <STEM> — …` and IDs
`<STEM>-<part>-<item>`, such as `JS86-S2-D02` and `JS86-S4-04`. It gets the row checks (nine
cells, a well-formed and unique ID, kind, status, and the cells of a verified or unreviewed row)
and the docstring check in both directions, and its verified rows enter
`checks/ledger-declarations.tsv`, so the Lean checks cover them. Its header must link the
source and give its SHA-256 and the date it was retrieved. It may catalog a part of its source:
the alg-d rules on the numbering 1..max, the header counts and the source index do not apply,
and the coverage report stays a report on the alg-d ledgers.

Only the Python standard library is used.
"""

from __future__ import annotations

import argparse
from collections import Counter
from dataclasses import dataclass, field
from pathlib import Path
import re
import sys

KINDS = {
    "definition", "theorem", "proposition", "lemma", "corollary", "example", "remark",
    "equation", "prose-claim", "exercise",
}
STATUSES = {"unreviewed", "existing", "bridged", "new-proved", "blocked", "non-propositional"}
VERIFIED = ("existing", "bridged", "new-proved")
STATUS_ORDER = ("unreviewed", "existing", "bridged", "new-proved", "blocked", "non-propositional")

LEDGER_DIR = Path("docs/ledger/algd")
SOURCE_INDEX = Path("docs/algd-source-index.md")
COVERAGE = Path("docs/algd-coverage.md")
DECLARATIONS = Path("checks/ledger-declarations.tsv")
LEAN_ROOTS = (Path("ProjectEpisteme"),)
MARKDOWN = ("README.md", "AGENTS.md", "docs")

ID_RE = re.compile(r"^ALGD-(C\d|SUP)-([A-Z0-9]+)-(\d{2}|[DRE]\d{2})$")
LEDGER_NAME = re.compile(r"(C\d|SUP)-([A-Z0-9]+)")
ITEM = r"\d{2}|[DRE]\d{2}"
SHA_RE = re.compile(r"[0-9a-f]{64}")
# A Markdown link `[text](destination)`, with its text and its destination.
LINK_RE = re.compile(r"\[([^\]]+)\]\(([^)\s]+)\)")


@dataclass(frozen=True)
class Family:
    """A source family other than alg-d, with one ledger per source document.

    A ledger `<STEM>.md` in `directory` uses the IDs `<STEM>-<part>-<item>`. `stem` and `part`
    are regular expressions. `item` is the source's number in two digits, or `D`, `R` or `E` and
    two digits, as in the alg-d ledgers. `layout` describes the file name in messages.
    """
    directory: Path
    stem: str
    part: str
    layout: str

    def id_re(self) -> re.Pattern[str]:
        return re.compile(rf"^(?:{self.stem})-(?:{self.part})-(?:{ITEM})$")


# To add a family, add a line here and the same prefix to `isSourceId` in
# `checks/LedgerDeclarations.lean`.
FAMILIES = (
    # Joyal–Street: `JS86.md` with IDs `JS86-S<section>-<item>`.
    Family(Path("docs/ledger/js"), stem=r"JS\d{2}", part=r"S\d+", layout="JS<yy>.md"),
)
# A source ID in a docstring: the prefix of a family, then capitals, digits and hyphens.
SOURCE_ID = "(?:" + "|".join(["ALGD", *(family.stem for family in FAMILIES)]) + ")-[A-Z0-9-]+"
SUPPLEMENTARY = "SUP"
CELL_SPLIT = re.compile(r"(?<!\\)\|")
# The header row of the item table.
COLUMNS = ["ID", "Kind", "Location", "Statement (paraphrase)", "mathlib candidates", "Lean",
           "Status", "Assumptions", "Review"]
CELLS = len(COLUMNS)
# A cell of the delimiter row under the header row of a table: `---`, `:---`, `---:`, `:---:`.
RULE_RE = re.compile(r":?-+:?")
NAME_RE = re.compile(r"`([^`\s]+)`")
TEXT_RE = re.compile(r"[^\W_]")
DATE_RE = re.compile(r"\d{4}-\d{2}-\d{2}")
# A Lean command that opens or closes a scope, with its name if it has one: `namespace A.B`,
# `section`, `@[expose] public section`, `noncomputable section A`, `mutual`, `end`, `end A.B`.
SCOPE_RE = re.compile(
    r"^[ \t]*(?:@\[[^\]\n]*\][ \t]*)?(?:(?:public|noncomputable|meta)[ \t]+)*"
    r"(namespace|section|mutual|end)(?!\S)(?:[ \t]+(\S+))?", re.MULTILINE)


@dataclass
class Row:
    cells: list[str]
    line: int

    @property
    def id(self) -> str:
        return self.cells[0]

    @property
    def kind(self) -> str:
        return self.cells[1].split(" ")[0]

    @property
    def location(self) -> str:
        return self.cells[2]

    @property
    def statement(self) -> str:
        return self.cells[3]

    @property
    def status(self) -> str:
        return self.cells[6]

    @property
    def lean(self) -> str:
        return self.cells[5]

    @property
    def review(self) -> str:
        return self.cells[8]

    @property
    def declaration(self) -> str | None:
        """The fully qualified name in backticks that opens the Lean cell, if there is one.

        Text may follow the name, for example `via …` with the declarations the proof uses.
        """
        match = NAME_RE.match(self.lean)
        return match.group(1) if match and "." in match.group(1) else None

    @property
    def is_exercise(self) -> bool:
        return self.kind == "exercise" or self.suffix.startswith("E")

    @property
    def suffix(self) -> str:
        """What follows the last hyphen of the ID, or nothing if the ID cell has no hyphen."""
        return self.id.rpartition("-")[2] if "-" in self.id else ""

    @property
    def is_numbered(self) -> bool:
        """Whether the ID ends with the source's own number, as `ALGD-C1-TEST-02` does."""
        return self.suffix.isdecimal()


@dataclass
class Ledger:
    path: Path
    scope: str
    slug: str
    header: dict[str, str] = field(default_factory=dict)
    rows: list[Row] = field(default_factory=list)
    family: Family | None = None

    @property
    def name(self) -> str:
        return self.path.stem

    @property
    def chapter(self) -> str:
        """The chapter number as a string, or "SUP" for a supplementary ledger."""
        return self.scope[1:] if self.scope.startswith("C") else self.scope

    @property
    def prefix(self) -> str:
        """What the title and every ID start with: `ALGD-C1-YONEDA`, or the stem `JS86`."""
        return self.slug if self.family else f"ALGD-{self.scope}-{self.slug}"

    def numbered(self) -> list[Row]:
        return [row for row in self.rows if row.is_numbered]

    def count(self, letter: str) -> int:
        return sum(1 for row in self.rows if row.suffix.startswith(letter))

    def malformed(self) -> list[Row]:
        """The rows without exactly nine cells. Their kind, status and Lean cell cannot be read."""
        return [row for row in self.rows if len(row.cells) != CELLS]


@dataclass
class Source:
    chapter: str
    slug: str
    file: str
    url: str | None
    date: str
    pages: int
    numbered: int
    definitions: int
    sha: str


def split_row(line: str) -> list[str]:
    return [cell.strip() for cell in CELL_SPLIT.split(line.strip())[1:-1]]


def leading_int(text: str) -> int | None:
    match = re.match(r"\s*(\d+)", text)
    return int(match.group(1)) if match else None


def has_text(cell: str) -> bool:
    """Whether a cell says something: it holds a letter or a digit.

    An empty cell does not, and neither does a placeholder such as `—`, `-`, `–`, `…` or `?`.
    """
    return bool(TEXT_RE.search(cell))


def read_ledger(root: Path, path: Path,
                family: Family | None = None) -> tuple[Ledger | None, list[str]]:
    """Read an alg-d ledger, or a ledger of `family`.

    The rows are read by their place, not by the look of their ID. The item table starts at
    the header row `COLUMNS`. From there to the next heading every line of a table is a row:
    a line that starts with `|`, and a line without it that directly continues the table,
    which Markdown renders as a row as well. A blank line inside the table does not end the
    rows. The row checks then report an ID cell that is misspelled or belongs to another
    document, and a line that does not split into nine cells.

    A table line outside the item table is a row too when its first cell starts like an ID of
    the family, so a row cannot leave the checks by leaving the table. The two-cell rows above
    the first row are the header fields.
    """
    where = path.relative_to(root)
    if family is None:
        match = LEDGER_NAME.fullmatch(path.stem)
        if not match:
            return None, [f"{where}: file name must be C<chapter>-<SLUG>.md or SUP-<SLUG>.md"]
        ledger = Ledger(path=where, scope=match.group(1), slug=match.group(2))
        like_id = re.compile(r"ALGD-")
    else:
        if not re.fullmatch(family.stem, path.stem):
            return None, [f"{where}: file name must be {family.layout}"]
        ledger = Ledger(path=where, scope="", slug=path.stem, family=family)
        like_id = re.compile(rf"(?:{family.stem})-")
    lines = path.read_text(encoding="utf-8").splitlines()
    errors = []
    if not lines or not lines[0].startswith(f"# {ledger.prefix} — "):
        errors.append(f"{where}:1: title must start with '# {ledger.prefix} — '")
    fenced = False     # inside a fenced code block
    has_items = False  # whether the file has an item table
    in_items = False   # between the header row of the item table and the next heading
    block = 0          # how many lines of one table precede this line without a gap
    for number, line in enumerate(lines, start=1):
        text = line.strip()
        if text.startswith("```"):
            fenced = not fenced
        elif not fenced and line.startswith("#"):
            in_items = False
        elif not fenced and (text.startswith("|") or (text and in_items and block)):
            cells = split_row(line)
            block += 1
            if block == 1 and cells == COLUMNS:
                has_items = in_items = True
            elif block == 2 and cells and all(RULE_RE.fullmatch(cell) for cell in cells):
                pass  # the delimiter row under a header row
            elif in_items or (cells and like_id.match(cells[0])):
                ledger.rows.append(Row(cells, number))
            elif len(cells) == 2 and not ledger.rows:
                ledger.header[cells[0]] = cells[1]
            continue
        block = 0
    if not has_items:
        errors.append(f"{where}:1: no item table; its header row is "
                      f"'| {' | '.join(COLUMNS)} |'")
    return ledger, errors


def read_sources(root: Path) -> tuple[dict[str, Source], list[str]]:
    """Read the source index and return the active revision of each PDF, by slug.

    The index keeps a row for every revision of a PDF that was read. The active revision, which
    the ledger is checked against, is the row with the latest printed date. Its place in the
    table does not matter, so an old row below a new one does not bring the old revision back.
    Two rows of one slug with the same printed date or the same SHA-256 are reported: the first
    pair does not say which revision is later, and the second lists one file twice.
    """
    revisions: dict[str, list[tuple[int, Source]]] = {}
    errors = []
    chapter = None
    path = root / SOURCE_INDEX
    for number, line in enumerate(path.read_text(encoding="utf-8").splitlines(), start=1):
        heading = re.match(r"## (?:Chapter (\d)|(Supplementary))", line)
        if heading:
            chapter = heading.group(1) or SUPPLEMENTARY
            continue
        if line.startswith("## "):
            chapter = None
            continue
        if chapter is None or not line.startswith("| ") or line.startswith("| ---"):
            continue
        cells = split_row(line)
        if len(cells) != 10 or cells[0] == "Slug":
            continue
        link = LINK_RE.match(cells[1])
        try:
            source = Source(
                chapter=chapter, slug=cells[0], file=link.group(1) if link else cells[1],
                url=link.group(2) if link else None,
                date=cells[4], pages=int(cells[6]), numbered=int(cells[7]),
                definitions=int(cells[8]), sha=cells[9].strip("`"))
        except ValueError:
            errors.append(f"{SOURCE_INDEX}:{number}: malformed source row")
            continue
        if source.url is None:
            # The ledger's link is compared with this one, so there has to be one.
            errors.append(f"{SOURCE_INDEX}:{number}: the File cell of {source.slug} must link "
                          f"the PDF as [file](URL)")
        if not DATE_RE.fullmatch(source.date):
            # The printed dates order the revisions, so they have to be comparable.
            errors.append(f"{SOURCE_INDEX}:{number}: printed date '{source.date}' of "
                          f"{source.slug} must be written YYYY-MM-DD")
        for line, earlier in revisions.setdefault(source.slug, []):
            if earlier.date == source.date:
                errors.append(f"{SOURCE_INDEX}:{number}: {source.slug} already has a revision "
                              f"printed {source.date} at line {line}, so the active revision is "
                              f"ambiguous")
            elif earlier.sha == source.sha:
                errors.append(f"{SOURCE_INDEX}:{number}: {source.slug} already has a revision "
                              f"with this SHA-256 at line {line}; a new revision is a different "
                              f"file")
        revisions[source.slug].append((number, source))
    # A date written YYYY-MM-DD sorts as text. Rows with equal dates are reported above, and
    # `max` keeps the first of them.
    sources = {slug: max((source for _, source in rows), key=lambda source: source.date)
               for slug, rows in revisions.items()}
    return sources, errors


def check_rows(ledger: Ledger) -> list[str]:
    """The checks of the rows that every ledger gets, whatever its source family."""
    errors = []
    where = ledger.path
    id_re = ledger.family.id_re() if ledger.family else ID_RE

    def error(row: Row | None, message: str) -> None:
        errors.append(f"{where}:{row.line if row else 1}: {message}")

    seen = Counter(row.cells[0] for row in ledger.rows if row.cells)
    for row in ledger.rows:
        if len(row.cells) != CELLS:
            error(row, f"{row.cells[0] if row.cells else 'row'} has {len(row.cells)} cells, "
                       f"not {CELLS}")
            continue
        match = id_re.match(row.id)
        if not row.id:
            error(row, "a row of the item table has an empty ID cell")
        elif not match or not row.id.startswith(ledger.prefix + "-"):
            error(row, f"{row.id} is not a well-formed ID for {ledger.prefix}")
        if seen[row.id] > 1:
            error(row, f"{row.id} appears {seen[row.id]} times")
        if row.kind not in KINDS:
            error(row, f"{row.id} has unknown kind '{row.kind}'")
        if row.status not in STATUSES:
            error(row, f"{row.id} has unknown status '{row.status}'")
        elif row.status in VERIFIED:
            if not has_text(row.location):
                error(row, f"{row.id} is {row.status}, so its Location cell must give the place "
                           f"in the source")
            if not has_text(row.statement):
                error(row, f"{row.id} is {row.status}, so its Statement cell must paraphrase the "
                           f"source")
            if not row.declaration:
                error(row, f"{row.id} is {row.status}, so its Lean cell must start with a fully "
                           f"qualified declaration in backticks")
            if not has_text(row.review):
                error(row, f"{row.id} is {row.status}, so its Review cell must record the "
                           f"comparison with the source")
        elif row.status == "unreviewed" and row.lean != "—":
            error(row, f"{row.id} is unreviewed, so its Lean cell must be '—'")
    return errors


def check_family_ledger(ledger: Ledger) -> list[str]:
    """Check a ledger of a family other than alg-d: its rows, and the pin of its source.

    The header links the source and gives the SHA-256 of the file that was read and the date it
    was retrieved. The ledger may catalog a part of the source, so nothing is required of the
    numbering.
    """
    errors = check_rows(ledger)
    header = ledger.header

    def error(message: str) -> None:
        errors.append(f"{ledger.path}:1: {message}")

    if not re.search(r"\]\([^)\s]+\)", header.get("Source", "")):
        error("header 'Source' must link the source document")
    if not SHA_RE.fullmatch(header.get("SHA-256", "")):
        error("header 'SHA-256' must give the 64 hexadecimal digits of the file that was read")
    if not DATE_RE.fullmatch(header.get("Retrieved", "")):
        error("header 'Retrieved' must give the date as YYYY-MM-DD")
    return errors


def check_ledger(ledger: Ledger, sources: dict[str, Source]) -> list[str]:
    errors = check_rows(ledger)
    where = ledger.path

    def error(row: Row | None, message: str) -> None:
        errors.append(f"{where}:{row.line if row else 1}: {message}")

    if ledger.malformed():
        return errors

    numbers = sorted(int(row.suffix) for row in ledger.numbered())
    header = ledger.header
    numbering = re.match(
        r"1[–-](\d+) \((\d+) items?, (\d+) equation labels?", header.get("Numbered items", ""))
    if not numbering:
        error(None, "header 'Numbered items' must read '1–N (k items, m equation labels…'")
    else:
        top, items, labels = (int(group) for group in numbering.groups())
        if numbers != list(range(1, top + 1)):
            missing = sorted(set(range(1, top + 1)) - set(numbers))
            extra = sorted(set(numbers) - set(range(1, top + 1)))
            error(None, f"numbered rows must be exactly 1..{top}; missing {missing}, extra {extra}")
        equations = sum(1 for row in ledger.numbered() if row.kind == "equation")
        if items + labels != top or labels != equations:
            error(None, f"header says {items} items and {labels} equation labels; "
                        f"rows have {len(numbers) - equations} and {equations}")
    for key, letter in (("Unnumbered definitions", "D"), ("Prose claims (R)", "R"),
                        ("Exercises", "E")):
        value = leading_int(header.get(key, ""))
        if value != ledger.count(letter):
            error(None, f"header '{key}' says {value}; there are {ledger.count(letter)} {letter} rows")

    source = sources.get(ledger.slug)
    if source is None:
        error(None, f"slug {ledger.slug} is not in {SOURCE_INDEX}")
        return errors
    if source.chapter != ledger.chapter:
        place = "the Supplementary section" if source.chapter == SUPPLEMENTARY else f"chapter {source.chapter}"
        error(None, f"{SOURCE_INDEX} places {ledger.slug} in {place}")
    expected = {
        "Printed date": source.date, "Pages": str(source.pages), "SHA-256": source.sha,
    }
    for key, value in expected.items():
        if header.get(key) != value:
            error(None, f"header '{key}' is '{header.get(key)}'; {SOURCE_INDEX} has '{value}'")
    # The link text names the PDF and the destination is the file that was hashed, so both
    # are compared with the index.
    linked = [url for text, url in LINK_RE.findall(header.get("Source", ""))
              if text == source.file]
    if not linked:
        error(None, f"header 'Source' does not link {source.file}")
    for url in linked:
        if source.url is not None and url != source.url:
            error(None, f"header 'Source' links {source.file} to '{url}'; {SOURCE_INDEX} has "
                        f"'{source.url}'")
    if numbering and int(numbering.group(1)) != source.numbered:
        error(None, f"{SOURCE_INDEX} gives {source.numbered} numbers; the ledger has {numbering.group(1)}")
    blocks = re.search(r"\((\d+) `定義\.` blocks?", header.get("Unnumbered definitions", ""))
    if not blocks or int(blocks.group(1)) != source.definitions:
        error(None, f"header 'Unnumbered definitions' must give the `定義.` block count "
                    f"{source.definitions} from {SOURCE_INDEX}")
    return errors


def blank_comments(text: str, docstrings: bool = False) -> str:
    """Replace the comments of a Lean source by spaces, keeping docstrings and line breaks.

    A line comment runs from `--` to the end of the line. A block comment `/- … -/` nests, and
    a docstring `/-- … -/` inside one is part of it. A docstring outside a comment is kept, and
    so is a string literal, where `--` and `/-` do not start a comment. With `docstrings`, the
    docstrings are replaced as well, which leaves the commands at the same positions.
    """
    out = list(text)
    size = len(text)

    def blank(start: int, end: int) -> None:
        for k in range(start, end):
            if out[k] != "\n":
                out[k] = " "

    def block_end(start: int) -> int:
        depth, k = 1, start + 2
        while k < size and depth:
            if text.startswith("/-", k):
                depth, k = depth + 1, k + 2
            elif text.startswith("-/", k):
                depth, k = depth - 1, k + 2
            else:
                k += 1
        return k

    i = 0
    while i < size:
        char = text[i]
        if text.startswith("--", i):
            end = text.find("\n", i)
            end = size if end < 0 else end
            blank(i, end)
            i = end
        elif text.startswith("/-", i):
            end = block_end(i)
            # `/--` opens a docstring, except in the empty comment `/--/`.
            if docstrings or not (text.startswith("/--", i) and not text.startswith("/--/", i)):
                blank(i, end)
            i = end
        elif char == '"':
            i += 1
            while i < size and text[i] != '"':
                i += 2 if text[i] == "\\" else 1
            i += 1
        elif char == "'" and text[i + 1:i + 3] == "\"'":
            i += 3  # the character literal '"' does not open a string
        else:
            i += 1
    return "".join(out)


def open_namespace(commands: list[tuple[int, str, str]], position: int) -> list[str]:
    """The components of the namespace that is open at `position`, by Lean's scope rules.

    `commands` lists the scope commands of a file as (position, keyword, name). `namespace A.B`
    and `section A.B` open one scope for each component, and a `section` without a name opens
    one scope without a name. `end A.B` closes the two innermost scopes, which have to be named
    `B` and `A`, whether a `namespace` or a `section` opened them. `end` closes an innermost
    scope without a name, or a `mutual` block. Lean rejects an `end` that does not match, so it
    is skipped here. Only a scope opened by `namespace` adds to the names of declarations.
    """
    stack: list[tuple[str, bool]] = []
    for start, word, name in commands:
        if start > position:
            break
        parts = name.split(".") if name else [""]
        if word == "end":
            if [header for header, _ in stack[-len(parts):]] == parts:
                del stack[-len(parts):]
        elif word == "mutual":
            stack.append(("", False))
        elif word == "section" or name:
            stack.extend((part, word == "namespace") for part in parts)
    return [header for header, named in stack if named]


def lean_ids(root: Path) -> tuple[dict[str, tuple[str, str]], list[str]]:
    """Map each source ID in a Lean docstring to its declaration and location.

    A docstring starts with one ID in backticks, or with several separated by commas. An ID
    starts with the prefix of a source family: `ALGD`, or the stem of a family in `FAMILIES`.
    Attributes and the modifiers of Lean's `declModifiers`, such as `public`, may stand between
    the docstring and the declaration. Comments are skipped, so a declaration that is commented
    out carries no ID. The scope commands are read outside comments and docstrings, where
    `section` and `end` are ordinary words.
    """
    found: dict[str, tuple[str, str]] = {}
    errors = []
    pattern = re.compile(
        rf"/--\s*(`{SOURCE_ID}`(?:,\s*`{SOURCE_ID}`)*).*?-/\s*(?:@\[[^\]]*\]\s*)*"
        r"(?:(?:private|public|protected|meta|noncomputable|unsafe|partial|nonrec)\s+)*"
        r"(?:theorem|lemma|def|abbrev|instance|structure|class|inductive)\s+([^\s:({\[]+)",
        re.DOTALL)
    for base in LEAN_ROOTS:
        for path in sorted((root / base).rglob("*.lean")):
            source = path.read_text(encoding="utf-8")
            text = blank_comments(source)
            scopes = [(m.start(), m.group(1), m.group(2) or "")
                      for m in SCOPE_RE.finditer(blank_comments(source, docstrings=True))]
            for match in pattern.finditer(text):
                full = ".".join([*open_namespace(scopes, match.start()), match.group(2)])
                line = text.count("\n", 0, match.start()) + 1
                where = f"{path.relative_to(root)}:{line}"
                for source_id in re.findall(rf"`({SOURCE_ID})`", match.group(1)):
                    if source_id in found:
                        errors.append(f"{where}: {source_id} is also used at {found[source_id][1]}")
                    found[source_id] = (full, where)
    return found, errors


def check_lean_links(ledgers: list[Ledger], ids: dict[str, tuple[str, str]]) -> list[str]:
    errors = []
    rows = {row.id: (ledger, row) for ledger in ledgers for row in ledger.rows}
    for source_id, (name, where) in sorted(ids.items()):
        if source_id not in rows:
            errors.append(f"{where}: {source_id} has no ledger row")
            continue
        ledger, row = rows[source_id]
        if row.status not in VERIFIED:
            errors.append(f"{where}: {source_id} is '{row.status}' in {ledger.path}; "
                          f"a declaration carrying the ID must be verified")
        elif row.declaration != name:
            errors.append(f"{ledger.path}:{row.line}: {source_id} names {row.declaration}, "
                          f"but the docstring at {where} is on {name}")
    for ledger in ledgers:
        for row in ledger.rows:
            name = row.declaration
            if row.status in VERIFIED and name and name.startswith("ProjectEpisteme."):
                if ids.get(row.id, (None,))[0] != name:
                    errors.append(f"{ledger.path}:{row.line}: {row.id} names {name}, whose "
                                  f"docstring must start with `{row.id}`")
    return errors


def anchors(path: Path) -> set[str]:
    result: set[str] = set()
    counts: Counter[str] = Counter()
    fenced = False
    for line in path.read_text(encoding="utf-8").splitlines():
        if line.startswith("```"):
            fenced = not fenced
        if fenced or not line.startswith("#"):
            continue
        text = line.lstrip("#").strip().lower()
        slug = re.sub(r"[^\w\- ]", "", text).replace(" ", "-")
        result.add(slug if counts[slug] == 0 else f"{slug}-{counts[slug]}")
        counts[slug] += 1
    return result


def check_links(root: Path) -> list[str]:
    errors = []
    files: list[Path] = []
    for entry in MARKDOWN:
        target = root / entry
        files.extend(sorted(target.rglob("*.md")) if target.is_dir() else [target])
    link = re.compile(r"\]\(([^)\s]+)\)")
    for path in files:
        if not path.is_file():
            continue
        fenced = False
        for number, line in enumerate(path.read_text(encoding="utf-8").splitlines(), start=1):
            if line.startswith("```"):
                fenced = not fenced
            if fenced:
                continue
            for match in link.finditer(line):
                href = match.group(1)
                if re.match(r"[a-z]+:", href):
                    continue
                file_part, _, anchor = href.partition("#")
                target = (path.parent / file_part).resolve() if file_part else path
                where = f"{path.relative_to(root)}:{number}"
                if not target.exists():
                    errors.append(f"{where}: broken link {href}")
                elif anchor and target.suffix == ".md" and anchor not in anchors(target):
                    errors.append(f"{where}: no heading for anchor #{anchor} in {file_part or path.name}")
    return errors


def verified(ledger: Ledger) -> int:
    return sum(1 for row in ledger.rows if row.status in VERIFIED)


def exercises(ledger: Ledger) -> int:
    return sum(1 for row in ledger.rows if row.is_exercise)


SUMMARY_HEAD = ["| Scope | PDFs cataloged | Numbers 1..max with a row | Ledger rows | Verified | Exercises cataloged |",
                "| --- | --- | --- | --- | --- | --- |"]


def _summary_counts(done: list[Ledger], in_index: list[Source]) -> tuple[int, ...]:
    """PDFs cataloged, PDFs in the index, numbers with a row, numbers available, rows, verified,
    exercises."""
    return (len(done), len(in_index), sum(len(ledger.numbered()) for ledger in done),
            sum(source.numbered for source in in_index), sum(len(ledger.rows) for ledger in done),
            sum(verified(ledger) for ledger in done), sum(exercises(ledger) for ledger in done))


def _summary_row(label: str, counts: tuple[int, ...]) -> str:
    cataloged, documents, numbers, available, rows, checked, exercises = counts
    if not cataloged:
        return f"| {label} | 0 / {documents} | 0 / {available} | — | — | not yet cataloged |"
    return (f"| {label} | {cataloged} / {documents} | {numbers} / {available} | {rows} | {checked} "
            f"| {exercises} |")


def coverage_blocks(ledgers: list[Ledger], sources: dict[str, Source]) -> dict[str, str]:
    chapters = sorted({source.chapter for source in sources.values() if source.chapter != SUPPLEMENTARY})
    scopes = [*chapters, SUPPLEMENTARY]
    by_scope = {scope: [ledger for ledger in ledgers if ledger.chapter == scope] for scope in scopes}
    in_index = {scope: [source for source in sources.values() if source.chapter == scope]
                for scope in scopes}

    summary = list(SUMMARY_HEAD)
    totals = [0] * 7
    for chapter in chapters:
        counts = _summary_counts(by_scope[chapter], in_index[chapter])
        summary.append(_summary_row(f"Chapter {chapter}", counts))
        totals = [total + value for total, value in zip(totals, counts)]
    summary.append(f"| **Chapters {chapters[0]}–{chapters[-1]}** | **{totals[0]} / {totals[1]}** "
                   f"| **{totals[2]} / {totals[3]}** | **{totals[4]}** | **{totals[5]}** | **{totals[6]}** |")
    # The main text is every row that is not an exercise. Exercises are counted on their own,
    # so a verified exercise does not raise the main-text count.
    checked = [row for chapter in chapters for ledger in by_scope[chapter] for row in ledger.rows
               if row.status in VERIFIED]
    main_text = [row for row in checked if not row.is_exercise]
    numbered_verified = sum(1 for row in main_text if row.is_numbered)
    summary.append("")
    summary.append(f"Verified main-text items: **{len(main_text)}** ({numbered_verified} numbered items "
                   f"and {len(main_text) - numbered_verified} definitions or prose claims). "
                   f"Exercises cataloged: **{totals[6]}** ({len(checked) - len(main_text)} verified).")
    if in_index[SUPPLEMENTARY] or by_scope[SUPPLEMENTARY]:
        summary += ["", f"Supplementary documents are outside the Chapter {chapters[0]}–{chapters[-1]} "
                        f"totals above:", "", *SUMMARY_HEAD,
                    _summary_row("Supplementary", _summary_counts(by_scope[SUPPLEMENTARY],
                                                                  in_index[SUPPLEMENTARY]))]

    head = ["| Ledger | Rows | Numbered (items + equations) | D | R | E | "
            + " | ".join(STATUS_ORDER) + " | Verified |",
            "| --- " * (7 + len(STATUS_ORDER)) + "|"]
    document = list(head)
    for scope in scopes:
        done = by_scope[scope]
        if not done:
            continue
        sums = Counter()
        for ledger in done:
            statuses = Counter(row.status for row in ledger.rows)
            equations = sum(1 for row in ledger.numbered() if row.kind == "equation")
            values = {
                "rows": len(ledger.rows), "numbered": len(ledger.numbered()), "equations": equations,
                "D": ledger.count("D"), "R": ledger.count("R"), "E": ledger.count("E"),
                **{status: statuses[status] for status in STATUS_ORDER}, "verified": verified(ledger),
            }
            sums.update(values)
            document.append(_document_row(f"[{ledger.name}](ledger/algd/{ledger.path.name})", values, ""))
        label = "Supplementary" if scope == SUPPLEMENTARY else f"Chapter {scope}"
        document.append(_document_row(label, sums, "**"))

    declarations = ["| Ledger ID | Lean declaration | Status |", "| --- | --- | --- |"]
    for ledger in ledgers:
        for row in ledger.rows:
            if row.status in VERIFIED:
                declarations.append(f"| {row.id} | `{row.declaration}` | {row.status} |")
    return {"summary": "\n".join(summary), "by-document": "\n".join(document),
            "verified": "\n".join(declarations)}


def _document_row(label: str, values, bold: str) -> str:
    items = values["numbered"] - values["equations"]
    cells = [label, values["rows"], f"{values['numbered']} ({items} + {values['equations']})",
             values["D"], values["R"], values["E"], *(values[s] for s in STATUS_ORDER), values["verified"]]
    return "| " + " | ".join(f"{bold}{cell}{bold}" for cell in cells) + " |"


def render_coverage(text: str, blocks: dict[str, str]) -> tuple[str, list[str]]:
    errors = []
    for name, body in blocks.items():
        pattern = re.compile(
            rf"(<!-- BEGIN GENERATED: {name} -->\n)(?:.*?\n)?(<!-- END GENERATED: {name} -->)",
            re.DOTALL)
        if not pattern.search(text):
            errors.append(f"{COVERAGE}: missing generated block '{name}'")
            continue
        text = pattern.sub(lambda m: m.group(1) + body + "\n" + m.group(2), text)
    return text, errors


def render_declarations(ledgers: list[Ledger]) -> str:
    """The verified rows as lines `ID<TAB>declaration`, for the Lean checks to read."""
    lines = [
        "# Generated by `python3 checks/ledger.py --write` from `docs/ledger/`. Do not edit it by hand.",
        "# One verified ledger row per line: the source ID, a tab, and the Lean declaration it names.",
        "# `checks/LedgerDeclarations.lean` and `checks/AxiomAudit.lean` read this file.",
    ]
    lines += [f"{row.id}\t{row.declaration}" for ledger in ledgers for row in ledger.rows
              if row.status in VERIFIED and row.declaration]
    return "\n".join(lines) + "\n"


def run(root: Path, write: bool = False) -> list[str]:
    root = root.resolve()
    sources, errors = read_sources(root)
    ledgers = []
    for path in sorted((root / LEDGER_DIR).glob("*.md")):
        ledger, problems = read_ledger(root, path)
        errors += problems
        if ledger:
            ledgers.append(ledger)
            errors += check_ledger(ledger, sources)
    # The ledgers of the other families. The coverage report below is about `ledgers` only.
    others = []
    for family in FAMILIES:
        directory = root / family.directory
        for path in sorted(directory.glob("*.md")) if directory.is_dir() else []:
            ledger, problems = read_ledger(root, path, family)
            errors += problems
            if ledger:
                others.append(ledger)
                errors += check_family_ledger(ledger)
    if any(ledger.malformed() for ledger in [*ledgers, *others]):
        # The remaining checks read the kind, status and Lean cell of every row. A row with the
        # wrong number of cells has none of them at a known position, so report it first.
        return errors + check_links(root)
    ids, problems = lean_ids(root)
    errors += problems
    errors += check_lean_links([*ledgers, *others], ids)

    coverage_path = root / COVERAGE
    current = coverage_path.read_text(encoding="utf-8")
    generated, problems = render_coverage(current, coverage_blocks(ledgers, sources))
    errors += problems
    declarations_path = root / DECLARATIONS
    declarations = render_declarations([*ledgers, *others])
    if write:
        coverage_path.write_text(generated, encoding="utf-8")
        declarations_path.write_text(declarations, encoding="utf-8")
    else:
        if generated != current:
            errors.append(f"{COVERAGE} is out of date; run `python3 checks/ledger.py --write`")
        if (not declarations_path.is_file()
                or declarations_path.read_text(encoding="utf-8") != declarations):
            errors.append(f"{DECLARATIONS} is out of date; run `python3 checks/ledger.py --write`")
    errors += check_links(root)
    return errors


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__.split("\n\n")[0])
    parser.add_argument("--write", action="store_true", help="regenerate the generated files first")
    parser.add_argument("--root", type=Path, default=Path(__file__).resolve().parents[1])
    args = parser.parse_args()
    errors = run(args.root, write=args.write)
    for error in errors:
        print(error)
    if errors:
        print(f"{len(errors)} ledger problem(s).")
        return 1
    print("Ledger checks passed.")
    return 0


if __name__ == "__main__":
    sys.exit(main())
