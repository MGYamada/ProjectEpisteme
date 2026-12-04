"""Tests for checks/ledger.py. Run with `python3 -m unittest discover -s checks/tests -v`."""

from __future__ import annotations

from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
import ledger  # noqa: E402

REPOSITORY = Path(__file__).resolve().parents[2]

INDEX = """# Source index

## Chapter 1: test

| Slug | File | Title | English working title | Printed date | Index-page date | Pages | Numbered | Definitions | SHA-256 |
| --- | --- | --- | --- | --- | --- | --- | --- | --- | --- |
| TEST | [test.pdf](https://example.test/test.pdf) | テスト | Test | 2026-01-01 | 2026-01-01 更新 | 3 | 2 | 1 | `abc123` |
"""

LEDGER = """# ALGD-C1-TEST — テスト (Test)

| Field | Value |
| --- | --- |
| Source | [test.pdf](https://example.test/test.pdf), Chapter 1 |
| Printed date | 2026-01-01 |
| Pages | 3 |
| SHA-256 | abc123 |
| Numbered items | 1–2 (1 item, 1 equation label: (2)) |
| Unnumbered definitions | 1 (1 `定義.` block, 0 introduced in prose) |
| Prose claims (R) | 0 |
| Exercises | 0 |

## Items

| ID | Kind | Location | Statement (paraphrase) | mathlib candidates | Lean | Status | Assumptions | Review |
| --- | --- | --- | --- | --- | --- | --- | --- | --- |
| ALGD-C1-TEST-D01 | definition | 定義, p.1 | A thing | `Foo` | — | unreviewed | — | candidate only |
| ALGD-C1-TEST-01 | theorem | 定理 1, p.1 | True holds | `trivial` | `ProjectEpisteme.Test.thm` | existing | — | verified |
| ALGD-C1-TEST-02 | equation | (2), p.2 | Labels a diagram | — | — | non-propositional | — | label only |

## Notes

- See the [index](../../algd-source-index.md) and [the items](#items).
"""

COVERAGE = """# Coverage

<!-- BEGIN GENERATED: summary -->
<!-- END GENERATED: summary -->

<!-- BEGIN GENERATED: by-document -->
<!-- END GENERATED: by-document -->

<!-- BEGIN GENERATED: verified -->
<!-- END GENERATED: verified -->
"""

LEAN = """namespace ProjectEpisteme.Test

/-- `ALGD-C1-TEST-01` (定理 1, p.1). True holds. -/
theorem thm : True := trivial

end ProjectEpisteme.Test
"""

INDEX_ROW = ("| TEST | [test.pdf](https://example.test/test.pdf) | テスト | Test | 2026-01-01 "
             "| 2026-01-01 更新 | 3 | 2 | 1 | `abc123` |\n")

THEOREM = "/-- `ALGD-C1-TEST-01` A test statement. -/\ntheorem thm : True := trivial\n"


class LedgerCheckTests(unittest.TestCase):
    def setUp(self):
        self.directory = TemporaryDirectory()
        self.root = Path(self.directory.name)
        files = {
            "docs/algd-source-index.md": INDEX,
            "docs/ledger/algd/C1-TEST.md": LEDGER,
            "docs/algd-coverage.md": COVERAGE,
            "ProjectEpisteme/Test.lean": LEAN,
            "README.md": "# Readme\n\nSee [coverage](docs/algd-coverage.md#coverage).\n",
        }
        for name, text in files.items():
            path = self.root / name
            path.parent.mkdir(parents=True, exist_ok=True)
            path.write_text(text, encoding="utf-8")
        (self.root / "checks").mkdir()
        self.assertEqual(ledger.run(self.root, write=True), [])

    def tearDown(self):
        self.directory.cleanup()

    def edit(self, name, old, new):
        path = self.root / name
        text = path.read_text(encoding="utf-8")
        self.assertIn(old, text)
        path.write_text(text.replace(old, new), encoding="utf-8")

    def assertProblem(self, fragment, write=True):
        errors = ledger.run(self.root, write=write)
        self.assertTrue(any(fragment in error for error in errors),
                        f"no problem containing {fragment!r} in {errors}")

    def test_fixture_passes(self):
        self.assertEqual(ledger.run(self.root), [])

    def test_generated_files(self):
        coverage = (self.root / "docs/algd-coverage.md").read_text(encoding="utf-8")
        self.assertIn("| Chapter 1 | 1 / 1 | 2 / 2 | 3 | 1 | 0 |", coverage)
        self.assertIn("| ALGD-C1-TEST-01 | `ProjectEpisteme.Test.thm` | existing |", coverage)
        declarations = (self.root / "checks/ledger-declarations.tsv").read_text(encoding="utf-8")
        self.assertEqual([line for line in declarations.splitlines() if not line.startswith("#")],
                         ["ALGD-C1-TEST-01\tProjectEpisteme.Test.thm"])

    def test_gap_in_numbering(self):
        self.edit("docs/ledger/algd/C1-TEST.md",
                  "| ALGD-C1-TEST-02 | equation | (2), p.2 | Labels a diagram | — | — | non-propositional | — | label only |\n",
                  "")
        self.assertProblem("numbered rows must be exactly 1..2; missing [2]")

    def test_duplicate_id(self):
        self.edit("docs/ledger/algd/C1-TEST.md", "ALGD-C1-TEST-02 |", "ALGD-C1-TEST-01 |")
        self.assertProblem("ALGD-C1-TEST-01 appears 2 times")

    def test_wrong_cell_count(self):
        self.edit("docs/ledger/algd/C1-TEST.md", "| A thing |", "| A | thing |")
        self.assertProblem("ALGD-C1-TEST-D01 has 10 cells, not 9")

    def test_escaped_pipe_is_one_cell(self):
        self.edit("docs/ledger/algd/C1-TEST.md", "| A thing |", "| A \\| thing |")
        self.assertEqual(ledger.run(self.root, write=True), [])

    def test_unknown_kind_and_status(self):
        self.edit("docs/ledger/algd/C1-TEST.md", "| definition | 定義", "| defn | 定義")
        self.edit("docs/ledger/algd/C1-TEST.md", "| unreviewed |", "| done |")
        self.assertProblem("unknown kind 'defn'")
        self.assertProblem("unknown status 'done'")

    def test_header_counts(self):
        self.edit("docs/ledger/algd/C1-TEST.md", "| Prose claims (R) | 0 |", "| Prose claims (R) | 1 |")
        self.assertProblem("header 'Prose claims (R)' says 1; there are 0 R rows")

    def test_equation_label_count(self):
        self.edit("docs/ledger/algd/C1-TEST.md", "| ALGD-C1-TEST-02 | equation |",
                  "| ALGD-C1-TEST-02 | remark |")
        self.assertProblem("header says 1 items and 1 equation labels")

    def test_source_index_mismatch(self):
        self.edit("docs/algd-source-index.md", "`abc123`", "`def456`")
        self.assertProblem("header 'SHA-256' is 'abc123'")
        self.edit("docs/algd-source-index.md", "| 3 | 2 | 1 |", "| 3 | 2 | 2 |")
        self.assertProblem("`定義.` block count 2")

    def test_source_link_must_match_the_index(self):
        """Issue #68: the label of the PDF in front of the URL of another file."""
        self.edit("docs/ledger/algd/C1-TEST.md", "[test.pdf](https://example.test/test.pdf)",
                  "[test.pdf](https://example.test/other.pdf)")
        self.assertEqual(ledger.run(self.root), [
            "docs/ledger/algd/C1-TEST.md:1: header 'Source' links test.pdf to "
            "'https://example.test/other.pdf'; docs/algd-source-index.md has "
            "'https://example.test/test.pdf'"])

    def test_source_link_follows_the_active_revision(self):
        """Issue #68: the URL is read from the row of the active revision."""
        moved = (INDEX_ROW.replace("2026-01-01", "2026-03-01").replace("abc123", "def456")
                 .replace("https://example.test/test.pdf", "https://example.test/v2/test.pdf"))
        self.edit("docs/algd-source-index.md", INDEX_ROW, moved + INDEX_ROW)
        self.edit("docs/ledger/algd/C1-TEST.md", "| Printed date | 2026-01-01 |",
                  "| Printed date | 2026-03-01 |")
        self.edit("docs/ledger/algd/C1-TEST.md", "| SHA-256 | abc123 |", "| SHA-256 | def456 |")
        self.assertEqual(ledger.run(self.root), [
            "docs/ledger/algd/C1-TEST.md:1: header 'Source' links test.pdf to "
            "'https://example.test/test.pdf'; docs/algd-source-index.md has "
            "'https://example.test/v2/test.pdf'"])
        self.edit("docs/ledger/algd/C1-TEST.md", "(https://example.test/test.pdf)",
                  "(https://example.test/v2/test.pdf)")
        self.assertEqual(ledger.run(self.root), [])

    def test_source_must_be_a_link(self):
        """Issue #68: the name of the PDF in brackets, without a destination, links nothing."""
        self.edit("docs/ledger/algd/C1-TEST.md", "[test.pdf](https://example.test/test.pdf)",
                  "[test.pdf]")
        self.assertEqual(ledger.run(self.root), [
            "docs/ledger/algd/C1-TEST.md:1: header 'Source' does not link test.pdf"])

    def test_source_index_must_link_the_pdf(self):
        """Issue #68: an index row without a link gives nothing to compare the ledger with."""
        self.edit("docs/algd-source-index.md", "[test.pdf](https://example.test/test.pdf)",
                  "test.pdf")
        self.assertEqual(ledger.run(self.root), [
            "docs/algd-source-index.md:7: the File cell of TEST must link the PDF as "
            "[file](URL)"])

    def add_revision(self, below, date="2026-03-01", sha="def456"):
        """Give TEST a second row in the source index, below or above its original row."""
        row = INDEX_ROW.replace("2026-01-01", date).replace("abc123", sha)
        self.edit("docs/algd-source-index.md", INDEX_ROW,
                  INDEX_ROW + row if below else row + INDEX_ROW)

    def test_newer_revision_is_active_wherever_its_row_stands(self):
        """Issue #48: the old revision in the last row does not validate a stale ledger."""
        path = self.root / "docs/algd-source-index.md"
        original = path.read_text(encoding="utf-8")
        where = "docs/ledger/algd/C1-TEST.md:1: header "
        for below in (False, True):
            with self.subTest(new_row_below=below):
                self.add_revision(below)
                self.assertEqual(ledger.run(self.root), [
                    where + "'Printed date' is '2026-01-01'; docs/algd-source-index.md has "
                            "'2026-03-01'",
                    where + "'SHA-256' is 'abc123'; docs/algd-source-index.md has 'def456'"])
                path.write_text(original, encoding="utf-8")

    def test_old_revision_is_kept_as_history(self):
        """Issue #48: the re-reviewed ledger passes with the old row kept, in either order."""
        self.edit("docs/ledger/algd/C1-TEST.md", "| Printed date | 2026-01-01 |",
                  "| Printed date | 2026-03-01 |")
        self.edit("docs/ledger/algd/C1-TEST.md", "| SHA-256 | abc123 |", "| SHA-256 | def456 |")
        path = self.root / "docs/algd-source-index.md"
        original = path.read_text(encoding="utf-8")
        for below in (False, True):
            with self.subTest(new_row_below=below):
                self.add_revision(below)
                self.assertEqual(ledger.run(self.root, write=True), [])
                # The two rows are one PDF with two numbers, not two PDFs with four.
                coverage = (self.root / "docs/algd-coverage.md").read_text(encoding="utf-8")
                self.assertIn("| Chapter 1 | 1 / 1 | 2 / 2 | 3 | 1 | 0 |", coverage)
                path.write_text(original, encoding="utf-8")

    def test_revisions_with_one_printed_date_are_ambiguous(self):
        """Issue #48: two rows of one PDF with the same printed date name no later revision."""
        path = self.root / "docs/algd-source-index.md"
        original = path.read_text(encoding="utf-8")
        for below in (False, True):
            with self.subTest(new_row_below=below):
                self.add_revision(below, date="2026-01-01")
                self.assertProblem("docs/algd-source-index.md:8: TEST already has a revision "
                                   "printed 2026-01-01 at line 7, so the active revision is "
                                   "ambiguous")
                path.write_text(original, encoding="utf-8")

    def test_revisions_with_one_hash_are_reported(self):
        """Issue #48: a row for a new revision that repeats the old hash is not a new file."""
        self.add_revision(below=True, sha="abc123")
        self.assertProblem("docs/algd-source-index.md:8: TEST already has a revision with this "
                           "SHA-256 at line 7; a new revision is a different file")

    def test_printed_date_must_be_comparable(self):
        """Issue #48: the printed dates order the revisions, so each one is YYYY-MM-DD."""
        self.edit("docs/algd-source-index.md", "| 2026-01-01 | 2026-01-01 更新 |",
                  "| 2026-1-1 | 2026-01-01 更新 |")
        self.assertProblem("docs/algd-source-index.md:7: printed date '2026-1-1' of TEST must be "
                           "written YYYY-MM-DD")

    def test_unreviewed_row_names_no_declaration(self):
        self.edit("docs/ledger/algd/C1-TEST.md", "| `Foo` | — | unreviewed |", "| `Foo` | `X.y` | unreviewed |")
        self.assertProblem("ALGD-C1-TEST-D01 is unreviewed, so its Lean cell must be '—'")

    def test_verified_row_needs_qualified_name(self):
        self.edit("docs/ledger/algd/C1-TEST.md", "`ProjectEpisteme.Test.thm`", "`thm`")
        self.assertProblem("ALGD-C1-TEST-01 is existing, so its Lean cell must start with a fully "
                           "qualified declaration in backticks")

    def test_verified_row_needs_leading_name(self):
        """Issue #40: the declaration must open the Lean cell, not follow other text."""
        self.edit("docs/ledger/algd/C1-TEST.md", "| `ProjectEpisteme.Test.thm` |",
                  "| see `ProjectEpisteme.Test.thm` |")
        self.assertProblem("ALGD-C1-TEST-01 is existing, so its Lean cell must start with a fully "
                           "qualified declaration in backticks")

    def test_verified_row_needs_review(self):
        """Issue #40: a verified row records how it was compared with the source."""
        for empty in ("", "—"):
            with self.subTest(review=empty):
                path = self.root / "docs/ledger/algd/C1-TEST.md"
                original = path.read_text(encoding="utf-8")
                self.edit("docs/ledger/algd/C1-TEST.md", "| existing | — | verified |",
                          f"| existing | — | {empty} |")
                self.assertProblem("ALGD-C1-TEST-01 is existing, so its Review cell must record "
                                   "the comparison with the source")
                path.write_text(original, encoding="utf-8")

    def test_leading_name_and_review_fail_together(self):
        """Issue #40, as reported: text before the name and an empty review."""
        self.edit("docs/ledger/algd/C1-TEST.md",
                  "| `ProjectEpisteme.Test.thm` | existing | — | verified |",
                  "| proved by `ProjectEpisteme.Test.thm` | existing | — |  |")
        self.assertProblem("its Lean cell must start with a fully qualified declaration")
        self.assertProblem("its Review cell must record the comparison with the source")

    def test_verified_row_needs_location_and_statement(self):
        """Issue #49: a verified row gives its place in the source and its statement.

        Each case reports the missing field and nothing else, so a row that lacks one of the two
        fields is not reported for the other.
        """
        path = self.root / "docs/ledger/algd/C1-TEST.md"
        original = path.read_text(encoding="utf-8")
        where = "docs/ledger/algd/C1-TEST.md:19: ALGD-C1-TEST-01 is existing, so its "
        location = where + "Location cell must give the place in the source"
        statement = where + "Statement cell must paraphrase the source"
        for empty in ("", "—", "-", "–", "…", "?"):
            for cells, expected in ((f"| {empty} | True holds |", [location]),
                                    (f"| 定理 1, p.1 | {empty} |", [statement]),
                                    (f"| {empty} | {empty} |", [location, statement])):
                with self.subTest(cells=cells):
                    self.edit("docs/ledger/algd/C1-TEST.md", "| 定理 1, p.1 | True holds |",
                              cells)
                    self.assertEqual(ledger.run(self.root, write=True), expected)
                    path.write_text(original, encoding="utf-8")

    def test_each_verified_status_needs_location_and_statement(self):
        """Issue #49: the rule holds for `existing`, `bridged` and `new-proved` alike."""
        path = self.root / "docs/ledger/algd/C1-TEST.md"
        original = path.read_text(encoding="utf-8")
        for status in ledger.VERIFIED:
            with self.subTest(status=status):
                self.edit("docs/ledger/algd/C1-TEST.md",
                          "| 定理 1, p.1 | True holds | `trivial` | `ProjectEpisteme.Test.thm` "
                          "| existing |",
                          f"| — |  | `trivial` | `ProjectEpisteme.Test.thm` | {status} |")
                self.assertProblem(f"ALGD-C1-TEST-01 is {status}, so its Location cell must give "
                                   f"the place in the source")
                self.assertProblem(f"ALGD-C1-TEST-01 is {status}, so its Statement cell must "
                                   f"paraphrase the source")
                path.write_text(original, encoding="utf-8")

    def test_via_notation_after_name(self):
        self.edit("docs/ledger/algd/C1-TEST.md", "| `ProjectEpisteme.Test.thm` |",
                  "| `ProjectEpisteme.Test.thm` via `Other.lemma`, `Another.lemma` |")
        self.assertEqual(ledger.run(self.root, write=True), [])
        declarations = (self.root / "checks/ledger-declarations.tsv").read_text(encoding="utf-8")
        self.assertIn("ALGD-C1-TEST-01\tProjectEpisteme.Test.thm\n", declarations)
        self.assertNotIn("Other.lemma", declarations)

    def test_docstring_must_match_ledger(self):
        self.edit("ProjectEpisteme/Test.lean", "theorem thm", "theorem thm'")
        self.assertProblem("but the docstring at ProjectEpisteme/Test.lean:3 is on ProjectEpisteme.Test.thm'")

    def test_verified_project_row_needs_docstring(self):
        self.edit("ProjectEpisteme/Test.lean", "`ALGD-C1-TEST-01` ", "")
        self.assertProblem("whose docstring must start with `ALGD-C1-TEST-01`")

    def test_shared_declaration(self):
        self.edit("docs/ledger/algd/C1-TEST.md",
                  "| `Foo` | — | unreviewed | — | candidate only |",
                  "| `Foo` | `ProjectEpisteme.Test.thm` | existing | — | verified |")
        self.assertProblem("ALGD-C1-TEST-D01 names ProjectEpisteme.Test.thm, whose docstring must start")
        self.edit("ProjectEpisteme/Test.lean", "`ALGD-C1-TEST-01` ", "`ALGD-C1-TEST-01`, `ALGD-C1-TEST-D01` ")
        self.assertEqual(ledger.run(self.root, write=True), [])
        self.edit("ProjectEpisteme/Test.lean", "theorem thm : True := trivial",
                  "theorem thm : True := trivial\n\n/-- `ALGD-C1-TEST-D01`. -/\ntheorem thm2 : True := trivial")
        self.assertProblem("ALGD-C1-TEST-D01 is also used at ProjectEpisteme/Test.lean:3")

    def test_docstring_id_must_be_verified(self):
        self.edit("docs/ledger/algd/C1-TEST.md", "`ProjectEpisteme.Test.thm` | existing", "— | unreviewed")
        self.assertProblem("ALGD-C1-TEST-01 is 'unreviewed'")

    def test_generated_files_out_of_date(self):
        self.edit("docs/ledger/algd/C1-TEST.md", "| non-propositional |", "| blocked |")
        errors = ledger.run(self.root)
        self.assertTrue(any("algd-coverage.md is out of date" in error for error in errors), errors)
        (self.root / "checks/ledger-declarations.tsv").write_text("# stale\n", encoding="utf-8")
        self.assertProblem("ledger-declarations.tsv is out of date", write=False)

    def test_broken_link_and_anchor(self):
        self.edit("docs/ledger/algd/C1-TEST.md", "(#items)", "(#nowhere)")
        self.assertProblem("no heading for anchor #nowhere")
        self.edit("README.md", "docs/algd-coverage.md#coverage", "docs/missing.md")
        self.assertProblem("broken link docs/missing.md")

    def test_commented_out_declaration_carries_no_id(self):
        """Issue #39: an ID on a commented-out declaration does not document the compiled one."""
        self.edit("ProjectEpisteme/Test.lean",
                  "/-- `ALGD-C1-TEST-01` (定理 1, p.1). True holds. -/\ntheorem thm : True := trivial\n",
                  "/- /-- `ALGD-C1-TEST-01` (定理 1, p.1). True holds. -/\n"
                  "theorem thm : True := trivial -/\n"
                  "theorem thm : True := trivial\n")
        self.assertProblem("ALGD-C1-TEST-01 names ProjectEpisteme.Test.thm, whose docstring must "
                           "start with `ALGD-C1-TEST-01`")

    def test_line_comment_carries_no_id(self):
        self.edit("ProjectEpisteme/Test.lean",
                  "/-- `ALGD-C1-TEST-01` (定理 1, p.1). True holds. -/\ntheorem thm",
                  "-- /-- `ALGD-C1-TEST-01` (定理 1, p.1). True holds. -/\ntheorem thm")
        self.assertProblem("whose docstring must start with `ALGD-C1-TEST-01`")

    def test_comment_markers_in_strings_and_docstrings(self):
        """A `--` or `/-` inside a string or a docstring does not hide the declarations after it."""
        self.edit("ProjectEpisteme/Test.lean", "namespace ProjectEpisteme.Test\n",
                  "namespace ProjectEpisteme.Test\n\n"
                  "def open : String := \"/- not a comment\"\n"
                  "def quote : Char := '\"'\n\n"
                  "/-- A docstring with -- and /- a nested comment -/ inside. -/\n"
                  "def other : Nat := 0\n")
        self.assertEqual(ledger.run(self.root, write=True), [])

    def test_blank_comments_keeps_positions(self):
        text = "a -- x\n/- b\n /-- c -/ -/ d /-- e -/ \"--\" f\n"
        blanked = ledger.blank_comments(text)
        self.assertEqual(blanked, "a" + " " * 5 + "\n" + " " * 4 + "\n" + " " * 13
                         + "d /-- e -/ \"--\" f\n")
        self.assertEqual(len(blanked), len(text))
        self.assertEqual(ledger.blank_comments(text, docstrings=True),
                         "a" + " " * 5 + "\n" + " " * 4 + "\n" + " " * 13 + "d" + " " * 10
                         + "\"--\" f\n")

    def assertResolves(self, lean):
        """The ID in `lean` is on `ProjectEpisteme.Test.thm`, the declaration its row names."""
        (self.root / "ProjectEpisteme/Test.lean").write_text(lean, encoding="utf-8")
        self.assertEqual(ledger.run(self.root, write=True), [])

    def test_compound_namespace_end(self):
        """Issue #51: `end Scratch.Inner` closes both nested namespaces, as in Lean."""
        self.assertResolves("namespace ProjectEpisteme.Test\n"
                            "namespace Scratch\n"
                            "namespace Inner\n"
                            "theorem helper : True := trivial\n"
                            "end Scratch.Inner\n\n"
                            + THEOREM + "end ProjectEpisteme.Test\n")

    def test_scopes_follow_lean_rules(self):
        """Issue #51: every name component and every section is a scope of its own."""
        helper = "theorem helper : True := trivial\n"
        cases = {
            "a compound namespace closed one component at a time":
                "namespace ProjectEpisteme.Test.Scratch\n" + helper + "end Scratch\n\n"
                + THEOREM + "end ProjectEpisteme.Test\n",
            "a section named like the namespace around it":
                "namespace ProjectEpisteme\nnamespace Test\nsection Test\n" + helper
                + "end Test\n\n" + THEOREM + "end Test\nend ProjectEpisteme\n",
            "one end for a section and the namespace inside it":
                "namespace ProjectEpisteme.Test\nsection Lemmas\nnamespace Scratch\n" + helper
                + "end Lemmas.Scratch\n\n" + THEOREM + "end ProjectEpisteme.Test\n",
            "sections without a name and a mutual block":
                "@[expose] public section\n\nnamespace ProjectEpisteme.Test\nnamespace Scratch\n"
                "noncomputable section\nmutual\n" + helper + "end\nend\nend Scratch\n\n"
                + THEOREM + "end ProjectEpisteme.Test\n",
            "the words in a docstring":
                "namespace ProjectEpisteme.Test\n\n/-- The global\nsection functor, in the\n"
                "namespace Hidden, and the\nend Test of the proof. -/\ndef other : Nat := 0\n\n"
                + THEOREM + "end ProjectEpisteme.Test\n",
        }
        for label, lean in cases.items():
            with self.subTest(label):
                self.assertResolves(lean)

    def test_declaration_inside_nested_namespaces(self):
        """Issue #51: the namespaces still open at the declaration all enter its name."""
        (self.root / "ProjectEpisteme/Test.lean").write_text(
            "namespace ProjectEpisteme.Test\nsection Lemmas\nnamespace Scratch.Inner\n" + THEOREM
            + "end Inner\nend Lemmas.Scratch\nend ProjectEpisteme.Test\n", encoding="utf-8")
        self.assertProblem("ALGD-C1-TEST-01 names ProjectEpisteme.Test.thm, but the docstring at "
                           "ProjectEpisteme/Test.lean:4 is on "
                           "ProjectEpisteme.Test.Scratch.Inner.thm")

    def test_explicit_public_declaration(self):
        """Issue #70: `public` between the docstring and the declaration, as reported."""
        self.edit("docs/ledger/algd/C1-TEST.md", "`ProjectEpisteme.Test.thm`",
                  "`ProjectEpisteme.Test.demo`")
        (self.root / "ProjectEpisteme/Test.lean").write_text(
            "module\nnamespace ProjectEpisteme.Test\n\n"
            "/-- `ALGD-C1-TEST-01` Example statement. -/\n"
            "public theorem demo : True := trivial\n\n"
            "end ProjectEpisteme.Test\n", encoding="utf-8")
        self.assertEqual(ledger.lean_ids(self.root), (
            {"ALGD-C1-TEST-01": ("ProjectEpisteme.Test.demo", "ProjectEpisteme/Test.lean:4")}, []))
        self.assertEqual(ledger.run(self.root, write=True), [])

    def test_declaration_modifiers(self):
        """Issue #70: every modifier of Lean's `declModifiers` may precede the declaration."""
        declarations = (
            "public theorem thm : True := trivial",
            "@[simp] public protected theorem thm : True = True := rfl",
            "public meta def thm : Nat := 1",
            "public noncomputable unsafe def thm : Nat := 1",
            "private partial def thm (n : Nat) : Nat := thm n",
            "protected nonrec theorem thm : True := trivial",
        )
        for declaration in declarations:
            with self.subTest(declaration=declaration):
                self.assertResolves("module\nnamespace ProjectEpisteme.Test\n\n"
                                    "/-- `ALGD-C1-TEST-01` A test statement. -/\n"
                                    + declaration + "\n\nend ProjectEpisteme.Test\n")

    def test_verified_exercise_is_not_main_text(self):
        """Issue #41: one verified numbered theorem and one verified unnumbered exercise."""
        self.edit("docs/ledger/algd/C1-TEST.md", "| Exercises | 0 |", "| Exercises | 1 |")
        self.edit("docs/ledger/algd/C1-TEST.md",
                  "| ALGD-C1-TEST-02 | equation |",
                  "| ALGD-C1-TEST-E01 | exercise | 練習問題, p.3 | True holds again | — "
                  "| `ProjectEpisteme.Test.exercise` | new-proved | — | verified |\n"
                  "| ALGD-C1-TEST-02 | equation |")
        self.edit("ProjectEpisteme/Test.lean", "theorem thm : True := trivial\n",
                  "theorem thm : True := trivial\n\n"
                  "/-- `ALGD-C1-TEST-E01` (練習問題, p.3). -/\ntheorem exercise : True := trivial\n")
        self.assertEqual(ledger.run(self.root, write=True), [])
        coverage = (self.root / "docs/algd-coverage.md").read_text(encoding="utf-8")
        self.assertIn("Verified main-text items: **1** (1 numbered items and 0 definitions or prose "
                      "claims). Exercises cataloged: **1** (1 verified).", coverage)
        # The table still counts every verified row, exercises included.
        self.assertIn("| Chapter 1 | 1 / 1 | 2 / 2 | 4 | 2 | 1 |", coverage)

    def test_short_row_is_reported_with_its_line(self):
        """Issue #42: a row with too few cells gives a diagnostic, not an IndexError."""
        path = self.root / "docs/ledger/algd/C1-TEST.md"
        lines = path.read_text(encoding="utf-8").splitlines()
        number = next(i for i, line in enumerate(lines, start=1)
                      if line.startswith("| ALGD-C1-TEST-01 |"))
        lines[number - 1] = "| ALGD-C1-TEST-01 | theorem |"
        path.write_text("\n".join(lines) + "\n", encoding="utf-8")
        expected = f"docs/ledger/algd/C1-TEST.md:{number}: ALGD-C1-TEST-01 has 2 cells, not 9"
        self.assertIn(expected, ledger.run(self.root))
        self.assertIn(expected, ledger.run(self.root, write=True))
        result = subprocess.run(
            [sys.executable, str(REPOSITORY / "checks/ledger.py"), "--root", str(self.root)],
            capture_output=True, text=True, check=False)
        self.assertEqual(result.returncode, 1)
        self.assertIn(expected, result.stdout.splitlines())
        self.assertNotIn("Traceback", result.stdout + result.stderr)
        self.assertEqual(result.stderr, "")

    def test_row_without_cells(self):
        self.edit("docs/ledger/algd/C1-TEST.md",
                  "| ALGD-C1-TEST-02 | equation | (2), p.2 | Labels a diagram | — | — | non-propositional | — | label only |",
                  "| ALGD-C1-TEST-02")
        self.assertProblem("row has 0 cells, not 9")

    def test_row_without_space_after_the_pipe(self):
        """Issue #67: Markdown needs no space after the first `|` of a row."""
        self.edit("docs/ledger/algd/C1-TEST.md", "| ALGD-C1-TEST-01 |", "|ALGD-C1-TEST-01 |")
        self.assertEqual(ledger.run(self.root, write=True), [])
        declarations = (self.root / "checks/ledger-declarations.tsv").read_text(encoding="utf-8")
        self.assertIn("ALGD-C1-TEST-01\tProjectEpisteme.Test.thm\n", declarations)

    def test_row_is_read_whatever_its_id_cell_holds(self):
        """Issue #67: a row of the item table with a misspelled ID is reported, not dropped."""
        cases = {
            "ALDG-C1-TEST-D01": "ALDG-C1-TEST-D01 is not a well-formed ID for ALGD-C1-TEST",
            "algd-c1-test-d01": "algd-c1-test-d01 is not a well-formed ID for ALGD-C1-TEST",
            "D01": "D01 is not a well-formed ID for ALGD-C1-TEST",
            "": "a row of the item table has an empty ID cell",
        }
        for bad, problem in cases.items():
            with self.subTest(id=bad):
                self.edit("docs/ledger/algd/C1-TEST.md", "| ALGD-C1-TEST-D01 |", f"| {bad} |")
                self.assertProblem(f"docs/ledger/algd/C1-TEST.md:18: {problem}")
                (self.root / "docs/ledger/algd/C1-TEST.md").write_text(LEDGER, encoding="utf-8")

    def test_blank_line_does_not_end_the_rows(self):
        """Issue #67: the rows below a blank line in the item table are still rows."""
        self.edit("docs/ledger/algd/C1-TEST.md", "| ALGD-C1-TEST-02 | equation |",
                  "\n| ALGD-C1-TEST-02 | equation |")
        self.assertEqual(ledger.run(self.root, write=True), [])
        self.edit("docs/ledger/algd/C1-TEST.md", "| ALGD-C1-TEST-02 | equation |",
                  "| TEST-02 | equation |")
        self.assertProblem("docs/ledger/algd/C1-TEST.md:21: TEST-02 is not a well-formed ID for "
                           "ALGD-C1-TEST")

    def test_row_without_the_first_pipe(self):
        """Issue #67: a line that continues the table is a row in Markdown, so it is checked."""
        self.edit("docs/ledger/algd/C1-TEST.md", "| ALGD-C1-TEST-02 | equation |",
                  "ALGD-C1-TEST-02 | equation |")
        self.assertProblem("docs/ledger/algd/C1-TEST.md:20: equation has 8 cells, not 9")

    def test_row_outside_the_item_table(self):
        """A row under another heading is read as before, since its first cell starts like an ID."""
        row = ("| ALGD-C1-TEST-02 | equation | (2), p.2 | Labels a diagram | — | — "
               "| non-propositional | — | label only |\n")
        self.edit("docs/ledger/algd/C1-TEST.md", row, "")
        path = self.root / "docs/ledger/algd/C1-TEST.md"
        path.write_text(path.read_text(encoding="utf-8") + "\n" + row, encoding="utf-8")
        self.assertEqual(ledger.run(self.root, write=True), [])

    def test_tables_under_other_headings_are_not_rows(self):
        """The header table and a table in the notes are not part of the item table."""
        path = self.root / "docs/ledger/algd/C1-TEST.md"
        path.write_text(path.read_text(encoding="utf-8")
                        + "- The tests:\n\n  | Test | Lean |\n  | --- | --- |\n"
                          "  | the theorem | `ProjectEpisteme.Test.thm` |\n", encoding="utf-8")
        self.assertEqual(ledger.run(self.root, write=True), [])

    def test_item_table_is_required(self):
        """Issue #67: the rows are found through the header row of the item table."""
        self.edit("docs/ledger/algd/C1-TEST.md", "| ID | Kind |", "| Id | Kind |")
        self.assertProblem(
            "docs/ledger/algd/C1-TEST.md:1: no item table; its header row is '| ID | Kind "
            "| Location | Statement (paraphrase) | mathlib candidates | Lean | Status "
            "| Assumptions | Review |'")

    def test_short_row_does_not_rewrite_generated_files(self):
        coverage = (self.root / "docs/algd-coverage.md").read_text(encoding="utf-8")
        self.edit("docs/ledger/algd/C1-TEST.md", "| A thing |", "| A | thing |")
        self.assertProblem("ALGD-C1-TEST-D01 has 10 cells, not 9", write=True)
        self.assertEqual((self.root / "docs/algd-coverage.md").read_text(encoding="utf-8"), coverage)


SUP_INDEX = """
## Supplementary (outside the chapter lists)

| Slug | File | Title | English working title | Printed date | Index-page date | Pages | Numbered | Definitions | SHA-256 |
| --- | --- | --- | --- | --- | --- | --- | --- | --- | --- |
| EXTRA | [extra.pdf](https://example.test/extra.pdf) | 補遺 | Extra | 2026-02-01 | 2026-02-01 更新 | 2 | 1 | 0 | `fed987` |
"""

SUP_LEDGER = """# ALGD-SUP-EXTRA — 補遺 (Extra)

| Field | Value |
| --- | --- |
| Source | [extra.pdf](https://example.test/extra.pdf), supplementary |
| Printed date | 2026-02-01 |
| Pages | 2 |
| SHA-256 | fed987 |
| Numbered items | 1–1 (1 item, 0 equation labels) |
| Unnumbered definitions | 0 (0 `定義.` blocks) |
| Prose claims (R) | 1 |
| Exercises | 0 |

## Items

| ID | Kind | Location | Statement (paraphrase) | mathlib candidates | Lean | Status | Assumptions | Review |
| --- | --- | --- | --- | --- | --- | --- | --- | --- |
| ALGD-SUP-EXTRA-01 | theorem | 定理 1, p.1 | True holds again | `trivial` | `ProjectEpisteme.Test.thm` | existing | — | shares ALGD-C1-TEST-01 |
| ALGD-SUP-EXTRA-R01 | prose-claim | prose, p.2 | Something else | — | — | unreviewed | — | candidate only |
"""


class SupplementaryLedgerTests(unittest.TestCase):
    """A supplementary ledger `SUP-<SLUG>.md` shares declarations but not the chapter totals."""

    def setUp(self):
        self.directory = TemporaryDirectory()
        self.root = Path(self.directory.name)
        files = {
            "docs/algd-source-index.md": INDEX + SUP_INDEX,
            "docs/ledger/algd/C1-TEST.md": LEDGER,
            "docs/ledger/algd/SUP-EXTRA.md": SUP_LEDGER,
            "docs/algd-coverage.md": COVERAGE,
            "ProjectEpisteme/Test.lean": LEAN.replace(
                "`ALGD-C1-TEST-01` ", "`ALGD-C1-TEST-01`, `ALGD-SUP-EXTRA-01` "),
            "README.md": "# Readme\n",
        }
        for name, text in files.items():
            path = self.root / name
            path.parent.mkdir(parents=True, exist_ok=True)
            path.write_text(text, encoding="utf-8")
        (self.root / "checks").mkdir()
        self.assertEqual(ledger.run(self.root, write=True), [])

    def tearDown(self):
        self.directory.cleanup()

    def edit(self, name, old, new):
        path = self.root / name
        text = path.read_text(encoding="utf-8")
        self.assertIn(old, text)
        path.write_text(text.replace(old, new), encoding="utf-8")

    def assertProblem(self, fragment, write=True):
        errors = ledger.run(self.root, write=write)
        self.assertTrue(any(fragment in error for error in errors),
                        f"no problem containing {fragment!r} in {errors}")

    def test_fixture_passes(self):
        self.assertEqual(ledger.run(self.root), [])

    def test_not_counted_in_chapter_totals(self):
        coverage = (self.root / "docs/algd-coverage.md").read_text(encoding="utf-8")
        self.assertIn("| Chapter 1 | 1 / 1 | 2 / 2 | 3 | 1 | 0 |", coverage)
        self.assertIn("| **Chapters 1–1** | **1 / 1** | **2 / 2** | **3** | **1** | **0** |", coverage)
        self.assertIn("Verified main-text items: **1** (1 numbered items and 0 definitions", coverage)
        self.assertIn("Supplementary documents are outside the Chapter 1–1 totals above:", coverage)
        self.assertIn("| Supplementary | 1 / 1 | 1 / 1 | 2 | 1 | 0 |", coverage)
        self.assertIn("| **Supplementary** | **2** |", coverage)
        self.assertIn("| ALGD-SUP-EXTRA-01 | `ProjectEpisteme.Test.thm` | existing |", coverage)
        declarations = (self.root / "checks/ledger-declarations.tsv").read_text(encoding="utf-8")
        self.assertIn("ALGD-SUP-EXTRA-01\tProjectEpisteme.Test.thm\n", declarations)

    def test_not_yet_cataloged(self):
        (self.root / "docs/ledger/algd/SUP-EXTRA.md").unlink()
        self.edit("ProjectEpisteme/Test.lean", ", `ALGD-SUP-EXTRA-01`", "")
        self.assertEqual(ledger.run(self.root, write=True), [])
        coverage = (self.root / "docs/algd-coverage.md").read_text(encoding="utf-8")
        self.assertIn("| Supplementary | 0 / 1 | 0 / 1 | — | — | not yet cataloged |", coverage)

    def test_prefix_must_be_supplementary(self):
        self.edit("docs/ledger/algd/SUP-EXTRA.md", "| ALGD-SUP-EXTRA-R01 |", "| ALGD-C1-EXTRA-R01 |")
        self.assertProblem("ALGD-C1-EXTRA-R01 is not a well-formed ID for ALGD-SUP-EXTRA")

    def test_title_prefix(self):
        self.edit("docs/ledger/algd/SUP-EXTRA.md", "# ALGD-SUP-EXTRA — ", "# ALGD-C1-EXTRA — ")
        self.assertProblem("title must start with '# ALGD-SUP-EXTRA — '")

    def test_shared_docstring_required(self):
        self.edit("ProjectEpisteme/Test.lean", ", `ALGD-SUP-EXTRA-01`", "")
        self.assertProblem("ALGD-SUP-EXTRA-01 names ProjectEpisteme.Test.thm, whose docstring must start")

    def test_section_must_match_file_name(self):
        self.edit("docs/algd-source-index.md", SUP_INDEX, "")
        self.edit("docs/algd-source-index.md", "`abc123` |\n",
                  "`abc123` |\n" + SUP_INDEX.split("\n")[-2] + "\n")
        self.assertProblem("docs/algd-source-index.md places EXTRA in chapter 1")
        (self.root / "docs/ledger/algd/C1-TEST.md").rename(self.root / "docs/ledger/algd/SUP-TEST.md")
        self.assertProblem("docs/algd-source-index.md places TEST in chapter 1")

    def test_chapter_slug_in_supplementary_file(self):
        (self.root / "docs/ledger/algd/SUP-EXTRA.md").rename(self.root / "docs/ledger/algd/C1-EXTRA.md")
        self.assertProblem("places EXTRA in the Supplementary section")

    def test_file_name(self):
        (self.root / "docs/ledger/algd/SUP-EXTRA.md").rename(self.root / "docs/ledger/algd/X-EXTRA.md")
        self.assertProblem("file name must be C<chapter>-<SLUG>.md or SUP-<SLUG>.md")


FAMILY_LEDGER = """# JS99 — A test report (1999)

| Field | Value |
| --- | --- |
| Source | [report.pdf](https://example.test/report.pdf), a test report |
| SHA-256 | """ + "ab" * 32 + """ |
| Retrieved | 2026-01-02 |

## Items

| ID | Kind | Location | Statement (paraphrase) | mathlib candidates | Lean | Status | Assumptions | Review |
| --- | --- | --- | --- | --- | --- | --- | --- | --- |
| JS99-S1-D01 | definition | §1, p. 1 | A structure | `Foo.Bar` | `Foo.Bar` | existing | — | verified |
| JS99-S2-04 | theorem | §2, Theorem 4, p. 2 | True holds | `trivial` | `ProjectEpisteme.Test.familyThm` | new-proved | — | verified |
| JS99-S4-R01 | prose-claim | §4, p. 9 | A later claim | — | — | unreviewed | — | not started |

## Notes

- The report continues the [alg-d test ledger](../algd/C1-TEST.md).
"""

FAMILY_LEAN = """namespace ProjectEpisteme.Test

/-- `JS99-S2-04` (§2, Theorem 4, p. 2). True holds. -/
theorem familyThm : True := trivial

end ProjectEpisteme.Test
"""

FAMILY_THEOREM = "/-- `JS99-S2-04` (§2, Theorem 4, p. 2). True holds. -/\ntheorem familyThm"


class FamilyLedgerTests(unittest.TestCase):
    """A ledger of another source family, `docs/ledger/js/JS<yy>.md` with IDs `JS<yy>-…`.

    It gets the row checks and the docstring check, and its verified rows enter the declaration
    list. The alg-d source index, the numbering 1..max and the coverage report do not apply.
    """

    def setUp(self):
        self.directory = TemporaryDirectory()
        self.root = Path(self.directory.name)
        files = {
            "docs/algd-source-index.md": INDEX,
            "docs/ledger/algd/C1-TEST.md": LEDGER,
            "docs/ledger/js/JS99.md": FAMILY_LEDGER,
            "docs/algd-coverage.md": COVERAGE,
            "ProjectEpisteme/Test.lean": LEAN,
            "ProjectEpisteme/Family.lean": FAMILY_LEAN,
            "README.md": "# Readme\n",
        }
        for name, text in files.items():
            path = self.root / name
            path.parent.mkdir(parents=True, exist_ok=True)
            path.write_text(text, encoding="utf-8")
        (self.root / "checks").mkdir()
        self.assertEqual(ledger.run(self.root, write=True), [])

    def tearDown(self):
        self.directory.cleanup()

    def edit(self, name, old, new):
        path = self.root / name
        text = path.read_text(encoding="utf-8")
        self.assertIn(old, text)
        path.write_text(text.replace(old, new), encoding="utf-8")

    def assertProblem(self, fragment, write=True):
        errors = ledger.run(self.root, write=write)
        self.assertTrue(any(fragment in error for error in errors),
                        f"no problem containing {fragment!r} in {errors}")

    def test_fixture_passes(self):
        # The ledger has 04 and no 01–03, and no header counts: a partial catalog is allowed.
        self.assertEqual(ledger.run(self.root), [])

    def test_verified_rows_enter_the_declaration_list(self):
        declarations = (self.root / "checks/ledger-declarations.tsv").read_text(encoding="utf-8")
        self.assertEqual([line for line in declarations.splitlines() if not line.startswith("#")],
                         ["ALGD-C1-TEST-01\tProjectEpisteme.Test.thm",
                          "JS99-S1-D01\tFoo.Bar",
                          "JS99-S2-04\tProjectEpisteme.Test.familyThm"])

    def test_coverage_report_is_about_alg_d(self):
        coverage = (self.root / "docs/algd-coverage.md").read_text(encoding="utf-8")
        self.assertIn("| Chapter 1 | 1 / 1 | 2 / 2 | 3 | 1 | 0 |", coverage)
        self.assertNotIn("JS99", coverage)

    def test_declaration_list_must_be_current(self):
        self.edit("docs/ledger/js/JS99.md", "| `Foo.Bar` | existing |", "| `Foo.Baz` | existing |")
        self.assertProblem("checks/ledger-declarations.tsv is out of date", write=False)

    def test_verified_row_needs_the_id_in_the_docstring(self):
        self.edit("ProjectEpisteme/Family.lean", "`JS99-S2-04` (§2", "(§2")
        self.assertProblem("JS99-S2-04 names ProjectEpisteme.Test.familyThm, whose docstring "
                           "must start with `JS99-S2-04`")

    def test_docstring_on_another_declaration(self):
        self.edit("ProjectEpisteme/Family.lean", "theorem familyThm", "theorem other")
        self.assertProblem("JS99-S2-04 names ProjectEpisteme.Test.familyThm, but the docstring at "
                           "ProjectEpisteme/Family.lean:3 is on ProjectEpisteme.Test.other")

    def test_docstring_id_needs_a_row(self):
        self.edit("ProjectEpisteme/Family.lean", FAMILY_THEOREM,
                  "/-- `JS99-S2-05` A statement without a row. -/\ntheorem extra : True := trivial\n\n"
                  + FAMILY_THEOREM)
        self.assertProblem("ProjectEpisteme/Family.lean:3: JS99-S2-05 has no ledger row")

    def test_docstring_id_of_a_document_without_a_ledger(self):
        self.edit("ProjectEpisteme/Family.lean", FAMILY_THEOREM,
                  "/-- `JS91-S3-01` A statement of a report with no ledger. -/\n"
                  "theorem extra : True := trivial\n\n" + FAMILY_THEOREM)
        self.assertProblem("JS91-S3-01 has no ledger row")

    def test_docstring_id_on_an_unreviewed_row(self):
        self.edit("ProjectEpisteme/Family.lean", FAMILY_THEOREM,
                  "/-- `JS99-S4-R01` A statement. -/\ntheorem later : True := trivial\n\n"
                  + FAMILY_THEOREM)
        self.assertProblem("JS99-S4-R01 is 'unreviewed' in docs/ledger/js/JS99.md; "
                           "a declaration carrying the ID must be verified")

    def test_token_of_no_family_is_not_an_id(self):
        self.edit("ProjectEpisteme/Family.lean", FAMILY_THEOREM,
                  "/-- `ZZ99-S1-01` opens this docstring and is not a source ID. -/\n"
                  "theorem extra : True := trivial\n\n" + FAMILY_THEOREM)
        self.assertEqual(ledger.run(self.root), [])

    def test_id_must_be_well_formed(self):
        for bad in ("JS99-X2-04", "JS99-S2-4", "JS99-04", "JS99-S2-T04"):
            with self.subTest(bad=bad):
                self.edit("docs/ledger/js/JS99.md", "| JS99-S2-04 |", f"| {bad} |")
                self.assertProblem(f"{bad} is not a well-formed ID for JS99")
                self.edit("docs/ledger/js/JS99.md", f"| {bad} |", "| JS99-S2-04 |")

    def test_id_of_another_document(self):
        self.edit("docs/ledger/js/JS99.md", "| JS99-S4-R01 |", "| JS98-S4-R01 |")
        self.assertProblem("JS98-S4-R01 is not a well-formed ID for JS99")

    def test_row_without_space_after_the_pipe(self):
        """Issue #67, as reported: the verified row stays in the declaration list."""
        self.edit("docs/ledger/js/JS99.md", "| JS99-S1-D01 |", "|JS99-S1-D01 |")
        self.assertEqual(ledger.run(self.root, write=True), [])
        self.assertEqual(ledger.run(self.root), [])
        declarations = (self.root / "checks/ledger-declarations.tsv").read_text(encoding="utf-8")
        self.assertIn("JS99-S1-D01\tFoo.Bar\n", declarations)

    def test_misspelled_family_prefix(self):
        """Issue #67: a row with a mistyped family prefix is reported, not dropped."""
        for good, bad, line in (("JS99-S1-D01", "JZ99-S1-D01", 13), ("JS99-S4-R01", "S4-R01", 15)):
            with self.subTest(bad=bad):
                self.edit("docs/ledger/js/JS99.md", f"| {good} |", f"| {bad} |")
                expected = [f"docs/ledger/js/JS99.md:{line}: {bad} is not a well-formed ID "
                            f"for JS99"]
                self.assertEqual(ledger.run(self.root, write=True), expected)
                self.assertEqual(ledger.run(self.root), expected)
                (self.root / "docs/ledger/js/JS99.md").write_text(FAMILY_LEDGER, encoding="utf-8")
                self.assertEqual(ledger.run(self.root, write=True), [])

    def test_item_table_is_required(self):
        self.edit("docs/ledger/js/JS99.md", "| ID | Kind |", "| Item | Kind |")
        self.assertProblem("docs/ledger/js/JS99.md:1: no item table; its header row is")

    def test_duplicate_id(self):
        self.edit("docs/ledger/js/JS99.md", "| JS99-S4-R01 |", "| JS99-S2-04 |")
        self.assertProblem("JS99-S2-04 appears 2 times")

    def test_row_rules_are_shared(self):
        row = ("| JS99-S2-04 | theorem | §2, Theorem 4, p. 2 | True holds | `trivial` "
               "| `ProjectEpisteme.Test.familyThm` | new-proved | — | verified |")
        cases = {
            "Location": (row.replace("§2, Theorem 4, p. 2", "—"),
                         "JS99-S2-04 is new-proved, so its Location cell must give the place"),
            "Statement": (row.replace("True holds", "—"),
                          "JS99-S2-04 is new-proved, so its Statement cell must paraphrase"),
            "Review": (row.replace("| verified |", "| — |"),
                       "JS99-S2-04 is new-proved, so its Review cell must record"),
            "Lean": (row.replace("`ProjectEpisteme.Test.familyThm`", "—"),
                     "JS99-S2-04 is new-proved, so its Lean cell must start with"),
            "kind": (row.replace("| theorem |", "| claim |"), "JS99-S2-04 has unknown kind 'claim'"),
            "status": (row.replace("| new-proved |", "| done |"),
                       "JS99-S2-04 has unknown status 'done'"),
            "cells": (row.replace("| True holds |", "| True | holds |"),
                      "JS99-S2-04 has 10 cells, not 9"),
        }
        for name, (changed, problem) in cases.items():
            with self.subTest(cell=name):
                self.edit("docs/ledger/js/JS99.md", row, changed)
                self.assertProblem(problem)
                self.edit("docs/ledger/js/JS99.md", changed, row)

    def test_unreviewed_row_names_no_declaration(self):
        self.edit("docs/ledger/js/JS99.md", "| A later claim | — | — | unreviewed |",
                  "| A later claim | — | `Foo.Baz` | unreviewed |")
        self.assertProblem("JS99-S4-R01 is unreviewed, so its Lean cell must be '—'")

    def test_header_pins_the_source(self):
        sha = "ab" * 32
        cases = {
            "no link": ("| Source | [report.pdf](https://example.test/report.pdf), a test report |",
                        "| Source | report.pdf, a test report |",
                        "header 'Source' must link the source document"),
            "short hash": (f"| SHA-256 | {sha} |", "| SHA-256 | abc123 |",
                           "header 'SHA-256' must give the 64 hexadecimal digits"),
            "no hash": (f"| SHA-256 | {sha} |\n", "",
                        "header 'SHA-256' must give the 64 hexadecimal digits"),
            "date": ("| Retrieved | 2026-01-02 |", "| Retrieved | 2 January 2026 |",
                     "header 'Retrieved' must give the date as YYYY-MM-DD"),
        }
        for name, (old, new, problem) in cases.items():
            with self.subTest(header=name):
                self.edit("docs/ledger/js/JS99.md", old, new)
                self.assertProblem(f"docs/ledger/js/JS99.md:1: {problem}")
                (self.root / "docs/ledger/js/JS99.md").write_text(FAMILY_LEDGER, encoding="utf-8")

    def test_title_prefix(self):
        self.edit("docs/ledger/js/JS99.md", "# JS99 — ", "# JS98 — ")
        self.assertProblem("title must start with '# JS99 — '")

    def test_file_name(self):
        (self.root / "docs/ledger/js/JS99.md").rename(self.root / "docs/ledger/js/NOTES.md")
        self.assertProblem("docs/ledger/js/NOTES.md: file name must be JS<yy>.md")

    def test_links_are_checked(self):
        self.edit("docs/ledger/js/JS99.md", "../algd/C1-TEST.md", "../algd/C1-MISSING.md")
        self.assertProblem("docs/ledger/js/JS99.md:19: broken link ../algd/C1-MISSING.md")


class RepositoryTests(unittest.TestCase):
    def test_repository_passes(self):
        self.assertEqual(ledger.run(REPOSITORY), [])


if __name__ == "__main__":
    unittest.main()
