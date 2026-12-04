/-
Copyright (c) 2026 Masahiko G. Yamada. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Algebra.Category.Grp.Abelian
public import Mathlib.Algebra.Category.ModuleCat.EnoughInjectives
public import Mathlib.CategoryTheory.Abelian.RightDerived
public import Mathlib.CategoryTheory.Preadditive.Yoneda.Limits

/-!
# Injective modules and the derived functors of `Hom_R(M, −)`

Examples for the Abelian track, phases 3B and 3C of the design
(`docs/Project_Episteme_Design.md`, §3). The design asks for these checks in `ModuleCat R`.
They are not items of a source, so they have no ledger rows.

## Main declarations

* `ModuleCatExamples.exists_mono_injective`: every module has a monomorphism into an injective
  module (phase 3B).
* `ModuleCatExamples.nonempty_injectiveResolution`: every module has an injective resolution
  (phase 3B).
* `ModuleCatExamples.homFunctor M`: the additive functor `Hom_R(M, −)` from `R`-modules to
  abelian groups, as mathlib's `preadditiveCoyoneda.obj (op M)`.
* `ModuleCatExamples.rightDerivedZeroHomFunctorIso M`: the natural isomorphism `R⁰F ≅ F` for
  `F = Hom_R(M, −)` (phase 3C).
* `ModuleCatExamples.isZero_rightDerived_homFunctor_obj_injective`: `RⁿF(I)` is zero for an
  injective module `I` and `n > 0` (phase 3C).

## Size, choice and computability

`R` is a ring in a universe `u`, its modules are in a universe `v`, and `R` is `v`-small
(`Small.{v} R`), which holds for `u = v`. mathlib's instance of enough injectives for
`ModuleCat.{v} R` has this hypothesis: it transports the case of abelian groups along the
adjunction between restriction and coextension of scalars. The groups `Hom_R(M, N)` are in the
universe `v` of the modules. The injective resolutions and the derived functors are mathlib's
chosen ones, so the definitions are noncomputable and depend on `Classical.choice`.
-/

@[expose] public section

namespace ProjectEpisteme.ModuleCatExamples

open CategoryTheory Limits Opposite

universe v u

variable {R : Type u} [Ring R] [Small.{v} R]

/-- Every `R`-module has a monomorphism into an injective `R`-module. -/
theorem exists_mono_injective (M : ModuleCat.{v} R) :
    ∃ (I : ModuleCat.{v} R) (f : M ⟶ I), Injective I ∧ Mono f :=
  ⟨Injective.under M, Injective.ι M, inferInstance, inferInstance⟩

/-- Every `R`-module has an injective resolution. -/
theorem nonempty_injectiveResolution (M : ModuleCat.{v} R) : Nonempty (InjectiveResolution M) :=
  ⟨injectiveResolution M⟩

/-- The functor `Hom_R(M, −)` from `R`-modules to abelian groups. -/
abbrev homFunctor (M : ModuleCat.{v} R) : ModuleCat.{v} R ⥤ AddCommGrpCat.{v} :=
  preadditiveCoyoneda.obj (op M)

/-- For `F = Hom_R(M, −)`, the derived functor `R⁰F` is naturally isomorphic to `F`: the
functor `F` preserves finite limits, that is, it is left exact. -/
noncomputable def rightDerivedZeroHomFunctorIso (M : ModuleCat.{v} R) :
    (homFunctor M).rightDerived 0 ≅ homFunctor M :=
  (homFunctor M).rightDerivedZeroIsoSelf

/-- For `F = Hom_R(M, −)`, an injective module `I` and `n > 0`, the group `RⁿF(I)` is zero. -/
theorem isZero_rightDerived_homFunctor_obj_injective (M I : ModuleCat.{v} R) [Injective I]
    (n : ℕ) : IsZero (((homFunctor M).rightDerived (n + 1)).obj I) :=
  (homFunctor M).isZero_rightDerived_obj_injective_succ n I

end ProjectEpisteme.ModuleCatExamples
