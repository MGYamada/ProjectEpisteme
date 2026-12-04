/-
Copyright (c) 2026 Masahiko G. Yamada. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Algebra.Category.Grp.Zero
public import ProjectEpisteme.Abelian.ModuleCatExamples
public import ProjectEpisteme.Abelian.ModuleCatHom
public import ProjectEpisteme.Abelian.RightDerived.LongExactSequence

/-!
# Connecting morphisms of derived functors on modules

Examples for the Abelian track, phase 3D of the design (`docs/Project_Episteme_Design.md`, §3).
The design asks for a check of the connecting morphisms in a selected application. These
statements are not items of a source, so they have no ledger rows.

## Main declarations

* `ModuleCatExamples.rightDerivedδ_biprod_eq_zero`: for every additive functor `F` on
  `R`-modules, the connecting morphisms of the split sequence `M ⟶ M ⊞ N ⟶ N` are zero.
* `ModuleCatExamples.mono_rightDerivedδ_intMulShortComplex`: for `F = Hom(ℤ/n, −)` and the
  sequence `0 ⟶ ℤ ⟶ ℤ ⟶ ℤ/n ⟶ 0`, `n ≠ 0`, the connecting morphism `R⁰F(ℤ/n) ⟶ R¹F(ℤ)` is a
  monomorphism, and so is its composite `Hom(ℤ/n, ℤ/n) ⟶ R¹F(ℤ)` with the isomorphism
  `F ≅ R⁰F` (`mono_toRightDerivedZero_comp_rightDerivedδ_intMulShortComplex`).
* `ModuleCatExamples.not_isZero_homFunctor_zmod_zmod`: for `n ≥ 2` the group `Hom(ℤ/n, ℤ/n)`
  is not zero.
* `ModuleCatExamples.rightDerivedδ_intMulShortComplex_ne_zero`,
  `ModuleCatExamples.not_isZero_rightDerived_one_homFunctor_zmod_int`: for `n ≥ 2` this
  connecting morphism is not zero, and `R¹F(ℤ)` is not zero.

## Direction

The connecting morphism of `0 ⟶ ℤ ⟶ ℤ ⟶ ℤ/n ⟶ 0` goes from the derived functor at the
quotient `ℤ/n` to the derived functor of the next degree at the subobject `ℤ`. With the two ends
exchanged the statement would be false: `Hom(ℤ/n, ℤ)` is zero
(`isZero_homFunctor_zmod_int`), so a morphism out of it cannot be a monomorphism into a group
and be nonzero.

## Comparison with `Ext`

`R¹F(ℤ)` for `F = Hom(ℤ/n, −)` is the group `Ext¹(ℤ/n, ℤ)` of the source (Tôhoku §2.3,
pp. 25–26). mathlib defines `CategoryTheory.Abelian.Ext` with morphisms in the derived category
and has its own long exact sequences. This file does not use them. The functors
`F.rightDerived n` and their connecting morphisms are compared with them in
`ProjectEpisteme/Abelian/RightDerived/Ext.lean`, and `ProjectEpisteme/Abelian/ModuleCatExt.lean`
carries the statements of this file on `0 ⟶ ℤ ⟶ ℤ ⟶ ℤ/n ⟶ 0` to mathlib's `Ext`.

## Size, choice and computability

`R` is a ring in a universe `u` whose modules are in a universe `v`, with `Small.{v} R`, which
mathlib's instance of enough injectives for `ModuleCat.{v} R` needs. The sequence of abelian
groups is in `ModuleCat.{0} ℤ` and the functor `Hom(ℤ/n, −)` has values in `AddCommGrpCat.{0}`.
The statements are propositions and depend on `Classical.choice`.
-/

@[expose] public section

namespace ProjectEpisteme.ModuleCatExamples

open CategoryTheory Limits Opposite

universe v' u' v u

/-- For an additive functor `F` on `R`-modules, the connecting morphisms
`RⁿF(N) ⟶ Rⁿ⁺¹F(M)` of the split short exact sequence `M ⟶ M ⊞ N ⟶ N` are zero. -/
theorem rightDerivedδ_biprod_eq_zero {R : Type u} [Ring R] [Small.{v} R] {D : Type u'}
    [Category.{v'} D] [Abelian D] (F : ModuleCat.{v} R ⥤ D) [F.Additive] (M N : ModuleCat.{v} R)
    (n : ℕ) : rightDerivedδ F (biprod_shortExact M N) n = 0 :=
  rightDerivedδ_eq_zero_of_splitting F _ (ShortComplex.Splitting.ofHasBinaryBiproduct M N) n

/-- Every morphism of abelian groups from `ℤ/n` to `ℤ` is zero, for `n ≠ 0`. -/
theorem hom_zmod_int_eq_zero (n : ℕ) [NeZero n]
    (f : ModuleCat.of ℤ (ZMod n) ⟶ ModuleCat.of ℤ ℤ) : f = 0 := by
  ext (x : ZMod n)
  have h : (n : ℤ) • f.hom x = 0 := by
    rw [← map_smul]
    have hx : (n : ℤ) • x = 0 := by simp
    rw [hx, map_zero]
  have h' : (n : ℤ) * f.hom x = 0 := h
  exact (mul_eq_zero.1 h').resolve_left (Nat.cast_ne_zero.2 (NeZero.ne n))

/-- The group `Hom(ℤ/n, ℤ)` is zero for `n ≠ 0`. -/
theorem isZero_homFunctor_zmod_int (n : ℕ) [NeZero n] :
    IsZero ((homFunctor (ModuleCat.of ℤ (ZMod n))).obj (ModuleCat.of ℤ ℤ)) := by
  have : Subsingleton ((homFunctor (ModuleCat.of ℤ (ZMod n))).obj (ModuleCat.of ℤ ℤ)) :=
    ⟨fun f g => (hom_zmod_int_eq_zero n f).trans (hom_zmod_int_eq_zero n g).symm⟩
  exact AddCommGrpCat.isZero_of_subsingleton _

/-- The group `Hom(ℤ/n, ℤ/n)` is not zero for `n ≥ 2`: the identity is not the zero morphism. -/
theorem not_isZero_homFunctor_zmod_zmod (n : ℕ) (hn : 2 ≤ n) :
    ¬ IsZero ((homFunctor (ModuleCat.of ℤ (ZMod n))).obj (ModuleCat.of ℤ (ZMod n))) := by
  intro h
  have : Fact (1 < n) := ⟨hn⟩
  have h₁ : (𝟙 (ModuleCat.of ℤ (ZMod n)) : ModuleCat.of ℤ (ZMod n) ⟶ ModuleCat.of ℤ (ZMod n)) =
      0 :=
    (AddCommGrpCat.subsingleton_of_isZero h).elim _ _
  have h₂ : (1 : ZMod n) = 0 := congrArg (fun f => f.hom (1 : ZMod n)) h₁
  exact one_ne_zero h₂

/-- For `F = Hom(ℤ/n, −)` and `n ≠ 0`, the group `R⁰F(ℤ)` is zero: it is isomorphic to
`Hom(ℤ/n, ℤ)`. -/
theorem isZero_rightDerived_zero_homFunctor_zmod_int (n : ℕ) [NeZero n] :
    IsZero (((homFunctor (ModuleCat.of ℤ (ZMod n))).rightDerived 0).obj (ModuleCat.of ℤ ℤ)) :=
  (isZero_homFunctor_zmod_int n).of_iso
    ((rightDerivedZeroHomFunctorIso (ModuleCat.of ℤ (ZMod n))).app (ModuleCat.of ℤ ℤ))

/-- For `F = Hom(ℤ/n, −)` and the short exact sequence `0 ⟶ ℤ ⟶ ℤ ⟶ ℤ/n ⟶ 0`, `n ≠ 0`, the
connecting morphism `R⁰F(ℤ/n) ⟶ R¹F(ℤ)` is a monomorphism: the long sequence is exact at
`R⁰F(ℤ/n)` and `R⁰F(ℤ)` is zero. -/
theorem mono_rightDerivedδ_intMulShortComplex (n : ℕ) [NeZero n] :
    Mono (rightDerivedδ (homFunctor (ModuleCat.of ℤ (ZMod n)))
      (intMulShortComplex_shortExact n) 0) :=
  (rightDerived_map_g_δ_exact (homFunctor (ModuleCat.of ℤ (ZMod n)))
    (intMulShortComplex_shortExact n) 0).mono_g
      ((isZero_rightDerived_zero_homFunctor_zmod_int n).eq_of_src _ _)

/-- For `F = Hom(ℤ/n, −)` and the short exact sequence `0 ⟶ ℤ ⟶ ℤ ⟶ ℤ/n ⟶ 0`, `n ≠ 0`, the
connecting morphism `Hom(ℤ/n, ℤ/n) ⟶ R¹F(ℤ)`, the composite of the isomorphism
`F(ℤ/n) ≅ R⁰F(ℤ/n)` and of `rightDerivedδ`, is a monomorphism. Its source is not zero for
`n ≥ 2`, by `not_isZero_homFunctor_zmod_zmod`. -/
theorem mono_toRightDerivedZero_comp_rightDerivedδ_intMulShortComplex (n : ℕ) [NeZero n] :
    Mono ((rightDerivedZeroHomFunctorIso (ModuleCat.of ℤ (ZMod n))).inv.app
        (ModuleCat.of ℤ (ZMod n)) ≫
      rightDerivedδ (homFunctor (ModuleCat.of ℤ (ZMod n)))
        (intMulShortComplex_shortExact n) 0) := by
  exact mono_comp' inferInstance (mono_rightDerivedδ_intMulShortComplex n)

/-- For `F = Hom(ℤ/n, −)` and `n ≥ 2`, the connecting morphism `R⁰F(ℤ/n) ⟶ R¹F(ℤ)` of
`0 ⟶ ℤ ⟶ ℤ ⟶ ℤ/n ⟶ 0` is not zero: it is a monomorphism out of a nonzero group. -/
theorem rightDerivedδ_intMulShortComplex_ne_zero (n : ℕ) (hn : 2 ≤ n) :
    haveI : NeZero n := ⟨by omega⟩
    rightDerivedδ (homFunctor (ModuleCat.of ℤ (ZMod n))) (intMulShortComplex_shortExact n) 0 ≠
      0 := by
  have : NeZero n := ⟨by omega⟩
  intro h
  have hmono := mono_rightDerivedδ_intMulShortComplex n
  rw [h] at hmono
  have hz : IsZero (((homFunctor (ModuleCat.of ℤ (ZMod n))).rightDerived 0).obj
      (ModuleCat.of ℤ (ZMod n))) :=
    @IsZero.of_mono_zero _ _ _ _ _ hmono
  exact not_isZero_homFunctor_zmod_zmod n hn (hz.of_iso
    ((rightDerivedZeroHomFunctorIso (ModuleCat.of ℤ (ZMod n))).symm.app
      (ModuleCat.of ℤ (ZMod n))))

/-- For `F = Hom(ℤ/n, −)` and `n ≥ 2`, the group `R¹F(ℤ)` is not zero: a nonzero morphism
maps into it. In the notation of the source it is `Ext¹(ℤ/n, ℤ)`. -/
theorem not_isZero_rightDerived_one_homFunctor_zmod_int (n : ℕ) (hn : 2 ≤ n) :
    ¬ IsZero (((homFunctor (ModuleCat.of ℤ (ZMod n))).rightDerived 1).obj (ModuleCat.of ℤ ℤ)) :=
  fun h => rightDerivedδ_intMulShortComplex_ne_zero n hn (h.eq_of_tgt _ _)

end ProjectEpisteme.ModuleCatExamples
