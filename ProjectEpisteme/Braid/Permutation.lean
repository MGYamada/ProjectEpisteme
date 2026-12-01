/-
Copyright (c) 2026 Masahiko G. Yamada. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.GroupTheory.Perm.Sign
public import Mathlib.GroupTheory.Perm.Support
public import ProjectEpisteme.Braid.Artin

/-!
# The permutation of a braid

Library layer of the Monoidal track, phase 2B of the design and Phase 1 of the Joyal–Street
roadmap (§2.1).

The source of the braid groups is A. Joyal and R. Street, "Braided monoidal categories",
Macquarie Mathematics Report 860081 (1986), §2, Example 2. That example does not define the
permutation of a braid. The homomorphism is a deliverable of the roadmap (§2.1): the symmetric
quotient of §2.5 and the transport of colors in the colored braid category need it.
Ledger: `docs/ledger/js/JS86.md`, Notes.

`BraidGroup.toPerm n : BraidGroup n →* Equiv.Perm (Fin n)` sends the generator `σ i` to the
transposition of `i` and `i + 1`.

## Conventions

* `Equiv.Perm` multiplies by composition of functions: `(π * ρ) x = π (ρ x)`. `toPerm` is a
  homomorphism for this product, so `toPerm (a * b) x = toPerm a (toPerm b x)`.
* With this product a word `w : Fin n → A` is acted on from the right, `w ↦ w ∘ toPerm b`, and
  `w ∘ toPerm (a * b) = (w ∘ toPerm a) ∘ toPerm b`. In the colored braid category a braid `b`
  will therefore be a morphism from `w` to `w ∘ toPerm b`, and the composite `a ≫ b` will be the
  product `a * b`. `toPerm_σ_mul_σ_apply` checks the order on three strands: the word `(x, y, z)`
  goes to `(y, z, x)` under `σ 0 * σ 1`, which is the result of exchanging positions `0` and `1`
  first and positions `1` and `2` second.

## Main declarations

* `BraidGroup.toPerm`, `BraidGroup.toPerm_σ`, `BraidGroup.toPerm_surjective`.
* `BraidGroup.toPerm_σ_mul_σ`: the double crossing has the identity permutation, although
  `BraidGroup.σ_mul_σ_ne_one` shows that it is not the identity braid.
-/

@[expose] public section

namespace ProjectEpisteme

namespace BraidGroup

open Equiv

variable {n : ℕ}

/-- The transposition of the adjacent positions `i` and `i + 1` of `Fin n`. -/
def adjSwap (i : Fin (n - 1)) : Perm (Fin n) :=
  swap ⟨i.val, by omega⟩ ⟨i.val + 1, by omega⟩

theorem adjSwap_braid (i j : Fin (n - 1)) (h : i.val + 1 = j.val) :
    adjSwap i * adjSwap j * adjSwap i = adjSwap j * adjSwap i * adjSwap j := by
  have hab : (⟨i.val, by omega⟩ : Fin n) ≠ ⟨i.val + 1, by omega⟩ := by
    simp [Fin.ext_iff]
  have hac : (⟨i.val, by omega⟩ : Fin n) ≠ ⟨j.val + 1, by omega⟩ := by
    simp [Fin.ext_iff]
    omega
  have hbc : (⟨i.val + 1, by omega⟩ : Fin n) ≠ ⟨j.val + 1, by omega⟩ := by
    simp [Fin.ext_iff]
    omega
  have hj : (⟨j.val, by omega⟩ : Fin n) = ⟨i.val + 1, by omega⟩ := Fin.ext h.symm
  simp only [adjSwap, hj]
  rw [swap_comm (⟨i.val, by omega⟩ : Fin n) ⟨i.val + 1, by omega⟩,
    swap_comm (⟨i.val + 1, by omega⟩ : Fin n) ⟨j.val + 1, by omega⟩,
    swap_mul_swap_mul_swap hbc.symm hac.symm,
    swap_comm (⟨j.val + 1, by omega⟩ : Fin n) ⟨i.val + 1, by omega⟩,
    swap_comm (⟨i.val + 1, by omega⟩ : Fin n) ⟨i.val, by omega⟩,
    swap_mul_swap_mul_swap hab hac, swap_comm]

theorem adjSwap_comm (i j : Fin (n - 1)) (h : i.val + 1 < j.val) :
    adjSwap i * adjSwap j = adjSwap j * adjSwap i := by
  refine (Perm.disjoint_swap_swap ?_).commute
  simp [Fin.ext_iff]
  omega

/-- The underlying permutation of a braid: the homomorphism `B_n →* Equiv.Perm (Fin n)` that sends
`σ i` to the transposition of `i` and `i + 1`. -/
def toPerm (n : ℕ) : BraidGroup n →* Perm (Fin n) :=
  lift adjSwap adjSwap_braid adjSwap_comm

@[simp]
theorem toPerm_σ (i : Fin (n - 1)) : toPerm n (σ i) = adjSwap i :=
  lift_σ _ _ _ i

theorem toPerm_σ_apply_left (i : Fin (n - 1)) :
    toPerm n (σ i) ⟨i.val, by omega⟩ = ⟨i.val + 1, by omega⟩ := by
  simp [adjSwap]

theorem toPerm_σ_apply_right (i : Fin (n - 1)) :
    toPerm n (σ i) ⟨i.val + 1, by omega⟩ = ⟨i.val, by omega⟩ := by
  simp [adjSwap]

theorem toPerm_σ_apply_of_ne (i : Fin (n - 1)) (k : Fin n) (h₁ : k.val ≠ i.val)
    (h₂ : k.val ≠ i.val + 1) : toPerm n (σ i) k = k := by
  rw [toPerm_σ, adjSwap]
  exact swap_apply_of_ne_of_ne (by simpa [Fin.ext_iff] using h₁)
    (by simpa [Fin.ext_iff] using h₂)

/-- The double crossing `σ i * σ i` has the identity permutation. -/
theorem toPerm_σ_mul_σ (i : Fin (n - 1)) : toPerm n (σ i * σ i) = 1 := by
  rw [map_mul, toPerm_σ, adjSwap, swap_mul_self]

/-- The permutation does not determine the braid: `σ i * σ i` and `1` have the same permutation
and are different braids. -/
theorem toPerm_not_injective (i : Fin (n - 1)) : ¬ Function.Injective (toPerm n) := fun h ↦
  σ_mul_σ_ne_one i (h (by rw [toPerm_σ_mul_σ, map_one]))

/-- Every permutation is the permutation of a braid. -/
theorem toPerm_surjective (n : ℕ) : Function.Surjective (toPerm n) := by
  rw [← MonoidHom.range_eq_top]
  cases n with
  | zero => exact Subsingleton.elim _ _
  | succ k =>
    refine top_unique ?_
    rw [← Subgroup.closure_eq_top_of_mclosure_eq_top (Perm.mclosure_swap_castSucc_succ k),
      Subgroup.closure_le]
    rintro _ ⟨i, rfl⟩
    exact ⟨σ (n := k + 1) i, toPerm_σ (n := k + 1) i⟩

@[simp]
theorem toPerm_cast {m n : ℕ} (h : m = n) (b : BraidGroup m) (k : Fin n) :
    toPerm n (cast h b) k = Fin.cast h (toPerm m b (Fin.cast h.symm k)) := by
  subst h
  rfl

/-- The convention for `B_n → S_n` (roadmap §4, item 3). The composition order on three
strands with three colors: `toPerm 3 (σ 0 * σ 1)` sends `0`, `1` and `2` to `1`, `2` and `0`.
The word `w ∘ toPerm 3 (σ 0 * σ 1)` therefore reads
`(w 1, w 2, w 0)`, as `w` does after exchanging positions `0` and `1` first and positions `1` and
`2` second. -/
theorem toPerm_σ_mul_σ_apply :
    toPerm 3 (σ ⟨0, by decide⟩ * σ ⟨1, by decide⟩) 0 = 1 ∧
    toPerm 3 (σ ⟨0, by decide⟩ * σ ⟨1, by decide⟩) 1 = 2 ∧
    toPerm 3 (σ ⟨0, by decide⟩ * σ ⟨1, by decide⟩) 2 = 0 := by
  refine ⟨?_, ?_, ?_⟩ <;> simp [adjSwap, swap_apply_def, Fin.ext_iff]

end BraidGroup

/-! ## Axiom audit -/

/-- info: 'ProjectEpisteme.BraidGroup.toPerm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms BraidGroup.toPerm

/-- info: 'ProjectEpisteme.BraidGroup.toPerm_surjective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms BraidGroup.toPerm_surjective

end ProjectEpisteme
