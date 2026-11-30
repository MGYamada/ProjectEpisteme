/-
Copyright (c) 2026 Masahiko G. Yamada. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# alg-d, Chapter 2: 圏の「対数」, the real-number model

Source: alg-d, 「全ての概念はKan拡張である」, Chapter 2, `log.pdf`
(<https://alg-d.com/math/kan_extension/log.pdf>), printed date 2026-08-08,
SHA-256 `f5b97ba38438507d607cfda5022d253ae12c366d6c53bd38a8b0caa4d3073ae7`,
retrieved 2026-11-30. Ledger: `docs/ledger/algd/C2-LOG.md`.

The source motivates the operation `C * D` on categories by the operation `a * b := a^{log b}` on
positive real numbers (p.1). This module verifies that claim. It is separate from
`ProjectEpisteme.Category.AlgD.C2.Log` so that the categorical module does not import real
analysis.
-/

@[expose] public section

namespace ProjectEpisteme.AlgD.Log

/-- The operation `a * b := a^{log b}` on positive real numbers (p.1). -/
noncomputable def logMul (a b : ℝ) : ℝ := a ^ Real.log b

/-- `ALGD-C2-LOG-R01` (prose, p.1).
Unlike multiplication, the power `a^b` is not commutative (`2^3 ≠ 3^2`). The operation
`a * b := a^{log b}` on positive real numbers satisfies the distributive law
`(a × b) * c = (a * c) × (b * c)` and is commutative, `a * b = b * a`. -/
theorem logMul_distrib_comm :
    (2 : ℝ) ^ (3 : ℝ) ≠ (3 : ℝ) ^ (2 : ℝ) ∧
      ∀ {a b : ℝ}, 0 < a → 0 < b → ∀ c : ℝ,
        logMul (a * b) c = logMul a c * logMul b c ∧ logMul a b = logMul b a := by
  refine ⟨?_, fun {a b} ha hb c ↦ ⟨Real.mul_rpow ha.le hb.le, ?_⟩⟩
  · rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num,
      Real.rpow_natCast, Real.rpow_natCast]
    norm_num
  · rw [logMul, logMul, Real.rpow_def_of_pos ha, Real.rpow_def_of_pos hb, mul_comm]

/-! ## Axiom audit

The verified declaration depends only on `propext`, `Classical.choice` and `Quot.sound`. The
output is pinned with `#guard_msgs`, so `lake build` fails if it changes. -/

/-- info: 'ProjectEpisteme.AlgD.Log.logMul_distrib_comm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms ProjectEpisteme.AlgD.Log.logMul_distrib_comm

end ProjectEpisteme.AlgD.Log
