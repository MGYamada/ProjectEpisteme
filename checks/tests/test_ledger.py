"""Tests for checks/ledger.py. Run with `python3 -m unittest discover -s checks/tests -v`."""

from __future__ import annotations

from pathlib import Path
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
        lean = (self.root / "checks/LedgerDeclarations.lean").read_text(encoding="utf-8")
        self.assertIn('("ALGD-C1-TEST-01", `ProjectEpisteme.Test.thm)', lean)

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

    def test_unreviewed_row_names_no_declaration(self):
        self.edit("docs/ledger/algd/C1-TEST.md", "| `Foo` | — | unreviewed |", "| `Foo` | `X.y` | unreviewed |")
        self.assertProblem("ALGD-C1-TEST-D01 is unreviewed, so its Lean cell must be '—'")

    def test_verified_row_needs_qualified_name(self):
        self.edit("docs/ledger/algd/C1-TEST.md", "`ProjectEpisteme.Test.thm`", "`thm`")
        self.assertProblem("ALGD-C1-TEST-01 is existing but names no fully qualified declaration")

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
        (self.root / "checks/LedgerDeclarations.lean").write_text("-- stale\n", encoding="utf-8")
        self.assertProblem("LedgerDeclarations.lean is out of date", write=False)

    def test_broken_link_and_anchor(self):
        self.edit("docs/ledger/algd/C1-TEST.md", "(#items)", "(#nowhere)")
        self.assertProblem("no heading for anchor #nowhere")
        self.edit("README.md", "docs/algd-coverage.md#coverage", "docs/missing.md")
        self.assertProblem("broken link docs/missing.md")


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
        lean = (self.root / "checks/LedgerDeclarations.lean").read_text(encoding="utf-8")
        self.assertIn('("ALGD-SUP-EXTRA-01", `ProjectEpisteme.Test.thm)', lean)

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


class RepositoryTests(unittest.TestCase):
    def test_repository_passes(self):
        self.assertEqual(ledger.run(REPOSITORY), [])


if __name__ == "__main__":
    unittest.main()
