/-
Copyright (c) 2026 Masahiko G. Yamada. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import ProjectEpisteme.Abelian.DeltaFunctor.Universal
public import ProjectEpisteme.Abelian.RightDerived.LongExactSequence

/-!
# The right derived functors are the universal δ-functor

Library layer of the Abelian track, phase 3D of the design
(`docs/Project_Episteme_Design.md`, §3).

Source: A. Grothendieck, "Sur quelques points d'algèbre homologique", Tôhoku Math. J. 9 (1957),
§2.3, read in M. Barr's English translation, pp. 24–25, with Proposition 2.2.1 of §2.2, p. 22.
Ledger: `docs/ledger/tohoku/TOHOKU.md`.

The paper says that, when the right derived functors `RⁱF` of a covariant additive functor `F`
can be formed, `RF = (RⁱF)` is a cohomological functor, that is, an exact ∂-functor, and that
the canonical morphism `SF ⟶ RF` from the universal ∂-functor `SF` of the satellites of `F` is
an isomorphism if and only if `F` is left exact. This file states the first claim with the
∂-functors of `ProjectEpisteme/Abelian/DeltaFunctor/Basic.lean` and proves the "if" of the
second one without the satellites: the ∂-functor `RF` is universal, and for a left exact `F`
its component of degree 0 is `F`.

## Setting

`C` is an abelian category with enough injectives, `D` is an abelian category and `F : C ⥤ D`
is an additive functor. `F.rightDerived n` is mathlib's `CategoryTheory.Functor.rightDerived`,
and the connecting morphisms are `rightDerivedδ` of
`ProjectEpisteme/Abelian/RightDerived/LongExactSequence.lean`. "Left exact" is mathlib's
`PreservesFiniteLimits F` (ledger row `TOHOKU-C1S4-D04`).

## Main declarations

* `rightDerivedDeltaFunctor F`: the ∂-functor `RF`, with `RⁿF` in degree `n`.
* `rightDerivedDeltaFunctor_isExact`: `RF` is exact, for every additive `F`.
* `effaceable_rightDerived_succ`: `Rⁿ⁺¹F` is effaceable, because it vanishes on the injective
  objects.
* `rightDerivedDeltaFunctor_isUniversal`: `RF` is universal, for every additive `F`, by
  Proposition 2.2.1.
* `existsUnique_rightDerivedDeltaFunctor_hom`: for a left exact `F`, every natural
  transformation from `F` to the component of degree 0 of a ∂-functor `T'` extends to a unique
  morphism of ∂-functors `RF ⟶ T'`.
* `existsUnique_rightDerivedDeltaFunctor_iso`: for a left exact `F`, every universal ∂-functor
  whose component of degree 0 is isomorphic to `F` is isomorphic to `RF`, by a unique
  isomorphism of ∂-functors over the given one in degree 0.

## The degree 0

For an additive `F` that is not left exact, `RF` is still exact and universal, but its component
of degree 0 is `R⁰F`, with the natural transformation `F.toRightDerivedZero : F ⟶ R⁰F` of
mathlib, which need not be an isomorphism. For a left exact `F` it is one, and
`F.rightDerivedZeroIsoSelf : R⁰F ≅ F` is its inverse. The two statements for a left exact `F`
are written with this isomorphism: "extends `f₀ : F ⟶ T'⁰`" means that the component of degree 0
is `F.rightDerivedZeroIsoSelf.hom ≫ f₀`.

## Size, choice and computability

The objects and the morphisms of `C` and of `D` are in four universes, and the ∂-functors `T'`
of the universal property are those from `C` to `D`. `rightDerivedDeltaFunctor` is
noncomputable: the derived functors and their connecting morphisms depend on
`Classical.choice`. The other declarations are propositions.
-/

@[expose] public section

namespace ProjectEpisteme

open CategoryTheory Limits

universe v v' u u'

variable {C : Type u} [Category.{v} C] [Abelian C] [EnoughInjectives C]
  {D : Type u'} [Category.{v'} D] [Abelian D] (F : C ⥤ D) [F.Additive]

/-- The ∂-functor `RF = (RⁿF)` of the right derived functors of an additive functor `F`, in the
degrees `n ≥ 0`: the functor of degree `n` is `F.rightDerived n` and the connecting morphism of
a short exact sequence is `rightDerivedδ` (Tôhoku §2.3, p. 24). -/
noncomputable def rightDerivedDeltaFunctor : DeltaFunctor C D where
  obj n := F.rightDerived n
  δ hS n := rightDerivedδ F hS n
  δ_naturality hS hS' φ n := rightDerivedδ_naturality F hS hS' φ n
  map_g_δ hS n := rightDerived_map_g_comp_δ F hS n
  δ_map_f hS n := rightDerivedδ_comp_map_f F hS n

/-- The functor of degree `n` of the ∂-functor `RF` is `F.rightDerived n`. -/
@[simp]
theorem rightDerivedDeltaFunctor_obj (n : ℕ) :
    (rightDerivedDeltaFunctor F).obj n = F.rightDerived n :=
  rfl

/-- The connecting morphisms of the ∂-functor `RF` are `rightDerivedδ`. -/
@[simp]
theorem rightDerivedDeltaFunctor_δ {S : ShortComplex C} (hS : S.ShortExact) (n : ℕ) :
    (rightDerivedDeltaFunctor F).δ hS n = rightDerivedδ F hS n :=
  rfl

/-- `TOHOKU-C2S3-R02` (Tôhoku §2.3, p. 24).
The right derived functors `RⁿF` of an additive functor `F` on an abelian category with enough
injectives, with the connecting morphisms `rightDerivedδ`, form an exact ∂-functor: for every
short exact sequence `0 ⟶ A′ ⟶ A ⟶ A″ ⟶ 0` the long sequence
`R⁰F(A′) ⟶ R⁰F(A) ⟶ R⁰F(A″) ⟶ R¹F(A′) ⟶ ⋯` is exact. The functor `F` has no exactness
hypothesis. The sequence starts with a monomorphism, by `mono_rightDerived_zero_map_f`. -/
theorem rightDerivedDeltaFunctor_isExact : (rightDerivedDeltaFunctor F).IsExact where
  map_exact hS n := rightDerived_map_exact F hS n
  map_g_δ_exact hS n := rightDerived_map_g_δ_exact F hS n
  δ_map_f_exact hS n := rightDerivedδ_map_f_exact F hS n

/-- The right derived functors of positive degree of an additive functor are effaceable: they
send the injective objects to zero objects, and every object has a monomorphism into an
injective object (Tôhoku §2.2, p. 22). -/
theorem effaceable_rightDerived_succ (n : ℕ) : Effaceable (F.rightDerived (n + 1)) :=
  Effaceable.of_isZero_obj_of_injective fun I _ => F.isZero_rightDerived_obj_injective_succ n I

/-- The ∂-functor `RF` of the right derived functors of an additive functor `F` is universal:
it is exact and effaceable in the positive degrees (Proposition 2.2.1 of Tôhoku §2.2, p. 22).
Its component of degree 0 is `R⁰F`; see `existsUnique_rightDerivedDeltaFunctor_hom` for a left
exact `F`. -/
theorem rightDerivedDeltaFunctor_isUniversal : (rightDerivedDeltaFunctor F).IsUniversal :=
  DeltaFunctor.isUniversal_of_effaceable _ (rightDerivedDeltaFunctor_isExact F)
    (effaceable_rightDerived_succ F)

section LeftExact

variable [PreservesFiniteLimits F]

/-- `TOHOKU-C2S3-R03` (Tôhoku §2.3, pp. 24–25, the "if" part, with §2.2, p. 21).
If `F` is left exact, the right derived functors `RⁿF`, with their connecting morphisms and the
isomorphism `R⁰F ≅ F`, are the universal ∂-functor that reduces to `F` in degree 0: for every
∂-functor `T'`, every natural transformation `f₀ : F ⟶ T'⁰` extends to a unique morphism of
∂-functors `RF ⟶ T'`, whose component of degree 0 is the composite of `R⁰F ≅ F` and `f₀`. -/
theorem existsUnique_rightDerivedDeltaFunctor_hom (T' : DeltaFunctor C D) (f₀ : F ⟶ T'.obj 0) :
    ∃! f : rightDerivedDeltaFunctor F ⟶ T', f.app 0 = F.rightDerivedZeroIsoSelf.hom ≫ f₀ :=
  rightDerivedDeltaFunctor_isUniversal F T' (F.rightDerivedZeroIsoSelf.hom ≫ f₀)

/-- If `F` is left exact, every universal ∂-functor `T` with an isomorphism `e : F ≅ T⁰`, such
as the ∂-functor of the satellites of `F`, is isomorphic to the ∂-functor `RF` of the right
derived functors, by a unique isomorphism of ∂-functors whose component of degree 0 is the
composite of `R⁰F ≅ F` and `e` (Tôhoku §2.3, pp. 24–25, with §2.2, pp. 21–22). -/
theorem existsUnique_rightDerivedDeltaFunctor_iso {T : DeltaFunctor C D} (hT : T.IsUniversal)
    (e : F ≅ T.obj 0) :
    ∃! E : rightDerivedDeltaFunctor F ≅ T,
      E.hom.app 0 = F.rightDerivedZeroIsoSelf.hom ≫ e.hom :=
  (rightDerivedDeltaFunctor_isUniversal F).existsUnique_iso hT (F.rightDerivedZeroIsoSelf ≪≫ e)

end LeftExact

/-! ## Axiom audit -/

/-- info: 'ProjectEpisteme.rightDerivedDeltaFunctor_isExact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms rightDerivedDeltaFunctor_isExact

/-- info: 'ProjectEpisteme.existsUnique_rightDerivedDeltaFunctor_hom' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms existsUnique_rightDerivedDeltaFunctor_hom

/-- info: 'ProjectEpisteme.existsUnique_rightDerivedDeltaFunctor_iso' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms existsUnique_rightDerivedDeltaFunctor_iso

end ProjectEpisteme
