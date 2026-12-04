/-
Copyright (c) 2026 Masahiko G. Yamada. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
public import Mathlib.CategoryTheory.Abelian.DiagramLemmas.Four
public import Mathlib.Data.ZMod.Basic

/-!
# Short exact sequences of modules

Examples for the Abelian track, phase 3A of the design (`docs/Project_Episteme_Design.md`, §3).
The design asks for these checks in `ModuleCat R`. They are not items of a source, so they
have no ledger rows.

## Main declarations

* `ModuleCatExamples.biprod_shortExact`: the split sequence `M ⟶ M ⊞ N ⟶ N` is short exact.
* `ModuleCatExamples.isIso_τ₂_of_shortExact`: an application of the five lemma. A morphism of
  short exact sequences in an abelian category whose outer components are isomorphisms has an
  isomorphism in the middle. `ModuleCatExamples.isIso_τ₂_of_shortExact_moduleCat` is the case
  of modules.
* `ModuleCatExamples.intMulShortComplex n`: the sequence `ℤ ⟶ ℤ ⟶ ℤ/n` of abelian groups, with
  the multiplication by `n` and the reduction modulo `n`. It is short exact for `n ≠ 0`
  (`intMulShortComplex_shortExact`).

## Direction

`intMulShortComplex n` has ends that differ, so it shows which way the two morphisms of a short
complex go. For `n ≥ 2` the first morphism `S.f : S.X₁ ⟶ S.X₂` is a monomorphism and not an
epimorphism (`not_epi_intMulShortComplex_f`), and for `n ≠ 0` the second morphism
`S.g : S.X₂ ⟶ S.X₃` is an epimorphism and not a monomorphism (`not_mono_intMulShortComplex_g`).
So `S.X₁` is the subobject `A′` and `S.X₃` is the quotient `A″` of the source's
`0 ⟶ A′ ⟶ A ⟶ A″ ⟶ 0`, and the composite `S.f ≫ S.g` is in diagrammatic order.

## Size, choice and computability

`R` is a ring in a universe `u` and its modules are in a universe `v`. The sequence
`intMulShortComplex n` is in `ModuleCat.{0} ℤ`. The biproduct `M ⊞ N` is mathlib's chosen
biproduct, so the first statement depends on `Classical.choice`.
-/

@[expose] public section

namespace ProjectEpisteme.ModuleCatExamples

open CategoryTheory Limits

universe v u

/-- The split sequence `M ⟶ M ⊞ N ⟶ N` of modules, with the first injection and the second
projection, is short exact. -/
theorem biprod_shortExact {R : Type u} [Ring R] (M N : ModuleCat.{v} R) :
    (ShortComplex.mk (biprod.inl : M ⟶ M ⊞ N) (biprod.snd : M ⊞ N ⟶ N) (by simp)).ShortExact :=
  (ShortComplex.Splitting.ofHasBinaryBiproduct M N).shortExact

section FiveLemma

open ComposableArrows ZeroObject

variable {C : Type u} [Category.{v} C] [Abelian C]

/-- A short exact sequence, completed by zero objects, is an exact sequence of five objects. -/
theorem exact_mk₄_of_shortExact {S : ShortComplex C} (hS : S.ShortExact) :
    (mk₄ (0 : (0 : C) ⟶ S.X₁) S.f S.g (0 : S.X₃ ⟶ (0 : C))).Exact := by
  have := hS.mono_f
  have := hS.epi_g
  refine exact_of_δ₀ (exact₂_mk _ (by exact zero_comp) ?_)
    (exact_of_δ₀ (exact₂_mk _ S.zero hS.exact) (exact₂_mk _ (by exact comp_zero) ?_))
  · exact (ShortComplex.exact_iff_mono _ rfl).2 ‹Mono S.f›
  · exact (ShortComplex.exact_iff_epi _ rfl).2 ‹Epi S.g›

/-- An application of the five lemma: a morphism of short exact sequences in an abelian
category whose components on the two ends are isomorphisms is an isomorphism in the middle. -/
theorem isIso_τ₂_of_shortExact {S T : ShortComplex C} (hS : S.ShortExact) (hT : T.ShortExact)
    (φ : S ⟶ T) [IsIso φ.τ₁] [IsIso φ.τ₃] : IsIso φ.τ₂ := by
  let ψ : mk₄ (0 : (0 : C) ⟶ S.X₁) S.f S.g (0 : S.X₃ ⟶ (0 : C)) ⟶
      mk₄ (0 : (0 : C) ⟶ T.X₁) T.f T.g (0 : T.X₃ ⟶ (0 : C)) :=
    homMk₄ (𝟙 _) φ.τ₁ φ.τ₂ φ.τ₃ (𝟙 _) (by simp) φ.comm₁₂.symm φ.comm₂₃.symm (by simp)
  exact Abelian.isIso_of_epi_of_isIso_of_isIso_of_mono (exact_mk₄_of_shortExact hS)
    (exact_mk₄_of_shortExact hT) ψ (by dsimp [ψ]; infer_instance) (by dsimp [ψ]; infer_instance)
    (by dsimp [ψ]; infer_instance) (by dsimp [ψ]; infer_instance)

end FiveLemma

/-- The five lemma for modules: a morphism of short exact sequences of `R`-modules whose
components on the two ends are isomorphisms is an isomorphism in the middle. -/
theorem isIso_τ₂_of_shortExact_moduleCat {R : Type u} [Ring R]
    {S T : ShortComplex (ModuleCat.{v} R)} (hS : S.ShortExact) (hT : T.ShortExact) (φ : S ⟶ T)
    [IsIso φ.τ₁] [IsIso φ.τ₃] : IsIso φ.τ₂ :=
  isIso_τ₂_of_shortExact hS hT φ

/-- The sequence `ℤ ⟶ ℤ ⟶ ℤ/n` of abelian groups: the multiplication by `n`, and then the
reduction modulo `n`. -/
def intMulShortComplex (n : ℕ) : ShortComplex (ModuleCat.{0} ℤ) :=
  ShortComplex.mk (ModuleCat.ofHom (LinearMap.lsmul ℤ ℤ (n : ℤ)))
    (ModuleCat.ofHom (Int.castAddHom (ZMod n)).toIntLinearMap) (by
      ext
      simp)

/-- `0 ⟶ ℤ ⟶ ℤ ⟶ ℤ/n ⟶ 0` is short exact for `n ≠ 0`. -/
theorem intMulShortComplex_shortExact (n : ℕ) [NeZero n] : (intMulShortComplex n).ShortExact := by
  refine ModuleCat.shortComplex_shortExact _ ?_ ?_ ?_
  · intro (y : ℤ)
    change (y : ZMod n) = 0 ↔ ∃ x : ℤ, (n : ℤ) * x = y
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd]
    exact ⟨fun ⟨c, hc⟩ => ⟨c, hc.symm⟩, fun ⟨c, hc⟩ => ⟨c, hc.symm⟩⟩
  · intro (x : ℤ) (y : ℤ) h
    have h' : (n : ℤ) * x = (n : ℤ) * y := h
    have h'' : x = y := mul_left_cancel₀ (Nat.cast_ne_zero.2 (NeZero.ne n)) h'
    exact h''
  · intro (y : ZMod n)
    obtain ⟨x, rfl⟩ := ZMod.intCast_surjective y
    exact ⟨x, rfl⟩

/-- The multiplication by `n` on `ℤ` is not an epimorphism for `n ≥ 2`: the first morphism of
`0 ⟶ ℤ ⟶ ℤ ⟶ ℤ/n ⟶ 0` is the inclusion of a proper subobject. -/
theorem not_epi_intMulShortComplex_f (n : ℕ) (hn : 2 ≤ n) : ¬ Epi (intMulShortComplex n).f := by
  rw [ModuleCat.epi_iff_surjective]
  intro h
  obtain ⟨x, hx⟩ : ∃ x : ℤ, (n : ℤ) * x = 1 := h (1 : ℤ)
  have h₁ : ((n : ℕ) : ℤ) ∣ ((1 : ℕ) : ℤ) := ⟨x, by simpa using hx.symm⟩
  have h₂ : n = 1 := Nat.dvd_one.1 (Int.natCast_dvd_natCast.1 h₁)
  omega

/-- The reduction modulo `n` is not a monomorphism for `n ≠ 0`: the second morphism of
`0 ⟶ ℤ ⟶ ℤ ⟶ ℤ/n ⟶ 0` is the projection onto a proper quotient. -/
theorem not_mono_intMulShortComplex_g (n : ℕ) [NeZero n] : ¬ Mono (intMulShortComplex n).g := by
  rw [ModuleCat.mono_iff_injective]
  intro h
  have h₁ : ((n : ℤ) : ZMod n) = ((0 : ℤ) : ZMod n) := by simp
  have h₂ : (n : ℤ) = 0 := @h (n : ℤ) (0 : ℤ) h₁
  exact Nat.cast_ne_zero.2 (NeZero.ne n) h₂

end ProjectEpisteme.ModuleCatExamples
