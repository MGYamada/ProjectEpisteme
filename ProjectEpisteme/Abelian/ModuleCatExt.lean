/-
Copyright (c) 2026 Masahiko G. Yamada. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Ext.HasExt
public import ProjectEpisteme.Abelian.ModuleCatDelta
public import ProjectEpisteme.Abelian.RightDerived.Ext

/-!
# The derived functors of `Hom` on modules and mathlib's `Ext`

Examples for the Abelian track, phase 3D of the design (`docs/Project_Episteme_Design.md`, §3).
The design asks whether the derived functors `RⁿF` of this track are compared with mathlib's
`Ext` and its long exact sequence. `ProjectEpisteme/Abelian/RightDerived/Ext.lean` compares them
for every abelian category with enough injectives (ledger row `TOHOKU-C2S3-R05`). This file
reads the comparison in the category of modules and checks it on the sequence
`0 ⟶ ℤ ⟶ ℤ ⟶ ℤ/n ⟶ 0` of `ProjectEpisteme/Abelian/ModuleCatDelta.lean`. These statements are not
items of a source, so they have no ledger rows.

## Main declarations

* `ModuleCatExamples.rightDerivedHomFunctorIsoExt`: for an `R`-module `M`, the natural
  isomorphism `RⁿHom_R(M, −) ≅ Ext_R^n(M, −)`, where the right side is mathlib's
  `extFunctorObj M n`.
* `ModuleCatExamples.rightDerivedδ_comp_rightDerivedHomFunctorIsoExt`: these isomorphisms carry
  the connecting morphisms `rightDerivedδ` to the composition with the class
  `hS.extClass` of the short exact sequence, the connecting morphism of mathlib's long exact
  sequence of `Ext`.
* `ModuleCatExamples.injective_mk₀_comp_extClass_intMulShortComplex`: for `n ≠ 0`, the
  connecting map `Hom(ℤ/n, ℤ/n) ⟶ Ext¹(ℤ/n, ℤ)` of mathlib's sequence for
  `0 ⟶ ℤ ⟶ ℤ ⟶ ℤ/n ⟶ 0` is injective. The proof carries the statement
  `mono_rightDerivedδ_intMulShortComplex` on `rightDerivedδ` across the comparison.
* `ModuleCatExamples.not_subsingleton_ext_one_zmod_int`: for `n ≥ 2`, mathlib's group
  `Ext¹(ℤ/n, ℤ)` is not zero, because `R¹F(ℤ)` is not zero for `F = Hom(ℤ/n, −)`.

## Direction

The class of `0 ⟶ ℤ ⟶ ℤ ⟶ ℤ/n ⟶ 0` is an element of `Ext¹(ℤ/n, ℤ)`: its first variable is the
quotient and its second variable is the subobject. The connecting map sends `f : ℤ/n ⟶ ℤ/n` to
the composite of the class of `f` in `Ext⁰(ℤ/n, ℤ/n)` with the class of the sequence, in the
order of `≫`.

## Size, choice and computability

`R` is a ring in a universe `u` whose modules are in a universe `v`, with `Small.{v} R`. Then
mathlib has the instances `EnoughInjectives (ModuleCat.{v} R)` and
`HasExt.{v} (ModuleCat.{v} R)`, so that `Ext M N n : Type v`. The sequence of abelian groups is
in `ModuleCat.{0} ℤ`. `rightDerivedHomFunctorIsoExt` is noncomputable and depends on
`Classical.choice`; the other declarations are propositions.
-/

@[expose] public section

namespace ProjectEpisteme.ModuleCatExamples

open CategoryTheory Limits Opposite Abelian

universe v u

/-- For an `R`-module `M`, the natural isomorphism `RⁿHom_R(M, −) ≅ Ext_R^n(M, −)` between the
right derived functor of degree `n` of `Hom_R(M, −)` and mathlib's `extFunctorObj M n`: the
isomorphism `rightDerivedCoyonedaIsoExt` in the category of `R`-modules. -/
noncomputable def rightDerivedHomFunctorIsoExt {R : Type u} [Ring R] [Small.{v} R]
    (M : ModuleCat.{v} R) (n : ℕ) : (homFunctor M).rightDerived n ≅ extFunctorObj M n :=
  rightDerivedCoyonedaIsoExt M n

/-- The isomorphisms `RⁿHom_R(M, −) ≅ Ext_R^n(M, −)` commute with the connecting morphisms of a
short exact sequence of `R`-modules: `rightDerivedδ` corresponds to the composition
`x ↦ x.comp hS.extClass` with the class of the sequence, the connecting morphism of mathlib's
long exact sequence of `Ext`. -/
theorem rightDerivedδ_comp_rightDerivedHomFunctorIsoExt {R : Type u} [Ring R] [Small.{v} R]
    (M : ModuleCat.{v} R) {S : ShortComplex (ModuleCat.{v} R)} (hS : S.ShortExact) (n : ℕ) :
    rightDerivedδ (homFunctor M) hS n ≫ (rightDerivedHomFunctorIsoExt M (n + 1)).hom.app S.X₁ =
      (rightDerivedHomFunctorIsoExt M n).hom.app S.X₃ ≫
        AddCommGrpCat.ofHom (hS.extClass.postcomp M rfl) :=
  rightDerivedδ_comp_rightDerivedCoyonedaIsoExt M hS n

/-- For the short exact sequence `0 ⟶ ℤ ⟶ ℤ ⟶ ℤ/n ⟶ 0`, `n ≠ 0`, the connecting morphism
`Ext⁰(ℤ/n, ℤ/n) ⟶ Ext¹(ℤ/n, ℤ)` of mathlib's long exact sequence of `Ext`, the composition with
the class of the sequence, is a monomorphism. It corresponds to `rightDerivedδ` under the
comparison, and `rightDerivedδ` is a monomorphism by `mono_rightDerivedδ_intMulShortComplex`. -/
theorem mono_postcomp_extClass_intMulShortComplex (n : ℕ) [NeZero n] :
    Mono (AddCommGrpCat.ofHom ((intMulShortComplex_shortExact n).extClass.postcomp
      (ModuleCat.of ℤ (ZMod n)) (rfl : 0 + 1 = 1))) := by
  have hδ := mono_rightDerivedδ_intMulShortComplex n
  have h := rightDerivedδ_comp_rightDerivedHomFunctorIsoExt (ModuleCat.of ℤ (ZMod n))
    (intMulShortComplex_shortExact n) 0
  have h₁ : Mono ((rightDerivedHomFunctorIsoExt (ModuleCat.of ℤ (ZMod n)) (0 + 1)).app
      (intMulShortComplex n).X₁).hom := inferInstance
  have h₀ : Mono ((rightDerivedHomFunctorIsoExt (ModuleCat.of ℤ (ZMod n)) 0).app
      (intMulShortComplex n).X₃).inv := inferInstance
  have key : AddCommGrpCat.ofHom ((intMulShortComplex_shortExact n).extClass.postcomp
      (ModuleCat.of ℤ (ZMod n)) (rfl : 0 + 1 = 1)) =
      ((rightDerivedHomFunctorIsoExt (ModuleCat.of ℤ (ZMod n)) 0).app
        (intMulShortComplex n).X₃).inv ≫
      rightDerivedδ (homFunctor (ModuleCat.of ℤ (ZMod n))) (intMulShortComplex_shortExact n) 0 ≫
      ((rightDerivedHomFunctorIsoExt (ModuleCat.of ℤ (ZMod n)) (0 + 1)).app
        (intMulShortComplex n).X₁).hom := by
    exact (Iso.eq_inv_comp _).2 h.symm
  rw [key]
  exact mono_comp' h₀ (mono_comp' hδ h₁)

/-- For the short exact sequence `0 ⟶ ℤ ⟶ ℤ ⟶ ℤ/n ⟶ 0`, `n ≠ 0`, the connecting map
`Hom(ℤ/n, ℤ/n) ⟶ Ext¹(ℤ/n, ℤ)` of mathlib's long exact sequence of `Ext` is injective: it sends
`f` to the composite of its class `Ext.mk₀ f` with the class of the sequence. -/
theorem injective_mk₀_comp_extClass_intMulShortComplex (n : ℕ) [NeZero n] :
    Function.Injective fun f : ModuleCat.of ℤ (ZMod n) ⟶ ModuleCat.of ℤ (ZMod n) =>
      (Ext.mk₀ f).comp (intMulShortComplex_shortExact n).extClass (zero_add 1) := by
  have := mono_postcomp_extClass_intMulShortComplex n
  have hinj := (AddCommGrpCat.mono_iff_injective _).1 this
  intro f g hfg
  exact Ext.addEquiv₀.symm.injective (hinj hfg)

/-- For `n ≥ 2`, mathlib's group `Ext¹(ℤ/n, ℤ)` of abelian groups is not zero: it is isomorphic
to `R¹F(ℤ)` for `F = Hom(ℤ/n, −)`, which is not zero by
`not_isZero_rightDerived_one_homFunctor_zmod_int`. -/
theorem not_subsingleton_ext_one_zmod_int (n : ℕ) (hn : 2 ≤ n) :
    ¬ Subsingleton (Ext.{0} (ModuleCat.of ℤ (ZMod n)) (ModuleCat.of ℤ ℤ) 1) := by
  intro h
  have hz : IsZero ((extFunctorObj (ModuleCat.of ℤ (ZMod n)) 1).obj (ModuleCat.of ℤ ℤ)) :=
    @AddCommGrpCat.isZero_of_subsingleton _ h
  exact not_isZero_rightDerived_one_homFunctor_zmod_int n hn
    (hz.of_iso ((rightDerivedHomFunctorIsoExt (ModuleCat.of ℤ (ZMod n)) 1).app (ModuleCat.of ℤ ℤ)))

/-! ## Axiom audit -/

/-- info: 'ProjectEpisteme.ModuleCatExamples.injective_mk₀_comp_extClass_intMulShortComplex' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms injective_mk₀_comp_extClass_intMulShortComplex

/-- info: 'ProjectEpisteme.ModuleCatExamples.not_subsingleton_ext_one_zmod_int' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms not_subsingleton_ext_one_zmod_int

end ProjectEpisteme.ModuleCatExamples
