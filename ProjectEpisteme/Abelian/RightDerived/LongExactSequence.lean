/-
Copyright (c) 2026 Masahiko G. Yamada. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import ProjectEpisteme.Abelian.RightDerived.ShortExactResolution

/-!
# The right derived functors form a cohomological functor

Library layer of the Abelian track: the connecting morphisms of the right derived functors
`RⁿF` of an additive functor `F` and the long exact sequence of a short exact sequence.

Source: A. Grothendieck, "Sur quelques points d'algèbre homologique", Tôhoku Math. J. 9 (1957),
in the English translation of M. Barr, "Some aspects of homological algebra", §2.3, p. 24: if
`F` is covariant and its right derived functors `RⁱF` can be formed, then `RF = (RⁱF)` is a
cohomological functor. A cohomological functor is an exact ∂-functor (§2.1, pp. 20–21): a
system of additive functors with connecting morphisms `∂ : Tⁱ(A″) ⟶ Tⁱ⁺¹(A′)` for the exact
sequences `0 ⟶ A′ ⟶ A ⟶ A″ ⟶ 0`, natural in the exact sequence (axiom (i)), such that the long
sequence (2.1.1) is a complex (axiom (ii)) and is exact.

## Setting

`C` is an abelian category with enough injectives, `D` is an abelian category and `F : C ⥤ D`
is an additive functor. `F` is not assumed to be left exact, and no derived category is used.
`F.rightDerived n` is mathlib's `CategoryTheory.Functor.rightDerived`. A short exact sequence
is a short complex `S` with `hS : S.ShortExact`, and `A′ = S.X₁`, `A = S.X₂`, `A″ = S.X₃`.

## Main declarations

* `rightDerivedδ F hS n : (F.rightDerived n).obj S.X₃ ⟶ (F.rightDerived (n + 1)).obj S.X₁`: the
  connecting morphism. It is computed from the horseshoe resolution of `S`
  (`Horseshoe.resolution`).
* `rightDerivedδ_eq_δOfResolution`: the connecting morphism can be computed from every
  injective resolution `R` of `S` in the category of short complexes whose terms are short exact
  sequences, as the connecting morphism of the homology sequence of the short exact sequence of
  complexes `F(I₁) ⟶ F(I₂) ⟶ F(I₃)`; so it does not depend on the resolution.
  `rightDerivedδ_eq_of_injectiveResolutionSequence`, in
  `ProjectEpisteme/Abelian/RightDerived/InjectiveResolutionSequence.lean`, states this for three
  injective resolutions in `C` that form a short exact sequence of complexes.
* `rightDerivedδ_naturality`: axiom (i).
* `rightDerived_map_g_comp_δ`, `rightDerivedδ_comp_map_f`: axiom (ii). The third composite,
  `RⁿF(S.f) ≫ RⁿF(S.g) = 0`, holds for every functor that preserves zero morphisms.
* `rightDerived_map_exact`, `rightDerived_map_g_δ_exact`, `rightDerivedδ_map_f_exact`: the long
  sequence is exact at `RⁿF(S.X₂)`, at `RⁿF(S.X₃)` and at `Rⁿ⁺¹F(S.X₁)`.
* `mono_rightDerived_zero_map_f`: the long sequence starts with `0 ⟶ R⁰F(S.X₁)`.
* `rightDerivedδ_eq_zero_of_splitting`: the connecting morphisms of a split short exact sequence
  are zero.
* `rightDerived_app_comp_δ`: a natural transformation `F ⟶ G` induces a morphism of ∂-functors.

## Direction and sign

The connecting morphism goes from the derived functor of degree `n` at the quotient `S.X₃` to
the derived functor of degree `n + 1` at the subobject `S.X₁`. It is the connecting morphism of
the snake lemma, mathlib's `CategoryTheory.ShortComplex.ShortExact.δ`, with no sign: for a short
exact sequence of injective resolutions `I₁ ⟶ I₂ ⟶ I₃` of `S`, if `x₃` is a cocycle of `F(I₃)`
of degree `n`, `x₂` lifts it to `F(I₂)` and `x₁` in `F(I₁)` of degree `n + 1` maps to the
coboundary of `x₂`, then the connecting morphism sends the class of `x₃` to the class of `x₁`
(`CategoryTheory.ShortComplex.ShortExact.δ_eq`).

## Size, choice and computability

The objects and the morphisms of `C` and of `D` are in separate universes. `rightDerivedδ` is
noncomputable. It depends on `Classical.choice`, through the injective objects chosen by
`EnoughInjectives C`, the injective resolutions chosen by mathlib's
`CategoryTheory.Functor.rightDerived`, and mathlib's chosen kernels, cokernels and biproducts.
By `rightDerivedδ_eq_δOfResolution` its value does not depend on the choices made in the
horseshoe resolution.
-/

@[expose] public section

namespace ProjectEpisteme

open CategoryTheory Category Limits

universe v v' u u'

variable {C : Type u} [Category.{v} C] [Abelian C] [EnoughInjectives C]
  {D : Type u'} [Category.{v'} D] [Abelian D] (F : C ⥤ D) [F.Additive] {S T : ShortComplex C}

/-- The connecting morphism `∂ : RⁿF(A″) ⟶ Rⁿ⁺¹F(A′)` of the right derived functors of an
additive functor `F`, for a short exact sequence `0 ⟶ A′ ⟶ A ⟶ A″ ⟶ 0` in an abelian category
with enough injectives (Tôhoku §2.3, p. 24, with the ∂-functors of §2.1, p. 20). It is the
connecting morphism of the homology sequence of `F(I′) ⟶ F(I) ⟶ F(I″)`, where
`I′ ⟶ I ⟶ I″` is the short exact sequence of injective resolutions of the horseshoe lemma. -/
noncomputable def rightDerivedδ (hS : S.ShortExact) (n : ℕ) :
    (F.rightDerived n).obj S.X₃ ⟶ (F.rightDerived (n + 1)).obj S.X₁ :=
  RightDerived.δOfResolution F (Horseshoe.resolution hS)
    (Horseshoe.shortExact_resolution_cocomplex_X hS) n

/-- The connecting morphism is computed from any injective resolution `R` of the short exact
sequence `S` in the category of short complexes whose terms are short exact sequences: it is
the connecting morphism of the homology sequence of the short exact sequence of complexes
`F(I₁) ⟶ F(I₂) ⟶ F(I₃)` given by `R`, transported along the isomorphisms
`RⁿF(S.Xᵢ) ≅ Hⁿ(F(Iᵢ))`. In particular it does not depend on the resolution
(compare Tôhoku §2.3, p. 25). -/
theorem rightDerivedδ_eq_δOfResolution (hS : S.ShortExact) (R : InjectiveResolution S)
    (hR : ∀ n, (R.cocomplex.X n).ShortExact) (n : ℕ) :
    rightDerivedδ F hS n = RightDerived.δOfResolution F R hR n :=
  RightDerived.δOfResolution_eq F _ _ _ _ n

/-- Axiom (i) of a ∂-functor for the right derived functors (Tôhoku §2.1, p. 20, and §2.3,
p. 24): the connecting morphisms commute with the morphisms of short exact sequences. -/
theorem rightDerivedδ_naturality (hS : S.ShortExact) (hT : T.ShortExact) (φ : S ⟶ T) (n : ℕ) :
    (F.rightDerived n).map φ.τ₃ ≫ rightDerivedδ F hT n =
      rightDerivedδ F hS n ≫ (F.rightDerived (n + 1)).map φ.τ₁ :=
  RightDerived.δOfResolution_naturality F φ _ _ _ _ n

/-- Axiom (ii) of a ∂-functor for the right derived functors, at `RⁿF(A″)` (Tôhoku §2.1,
pp. 20–21, and §2.3, p. 24): the composite `RⁿF(A) ⟶ RⁿF(A″) ⟶ Rⁿ⁺¹F(A′)` is zero. -/
@[reassoc (attr := simp)]
theorem rightDerived_map_g_comp_δ (hS : S.ShortExact) (n : ℕ) :
    (F.rightDerived n).map S.g ≫ rightDerivedδ F hS n = 0 :=
  RightDerived.map_g_comp_δOfResolution F _ _ n

/-- Axiom (ii) of a ∂-functor for the right derived functors, at `Rⁿ⁺¹F(A′)` (Tôhoku §2.1,
pp. 20–21, and §2.3, p. 24): the composite `RⁿF(A″) ⟶ Rⁿ⁺¹F(A′) ⟶ Rⁿ⁺¹F(A)` is zero. -/
@[reassoc (attr := simp)]
theorem rightDerivedδ_comp_map_f (hS : S.ShortExact) (n : ℕ) :
    rightDerivedδ F hS n ≫ (F.rightDerived (n + 1)).map S.f = 0 :=
  RightDerived.δOfResolution_comp_map_f F _ _ n

/-- The long exact sequence of right derived functors is exact at `RⁿF(A)`: the sequence
`RⁿF(A′) ⟶ RⁿF(A) ⟶ RⁿF(A″)` is exact (Tôhoku §2.1, p. 21, and §2.3, p. 24). -/
theorem rightDerived_map_exact (hS : S.ShortExact) (n : ℕ) : (S.map (F.rightDerived n)).Exact :=
  RightDerived.exact_map_of_resolution F _ (Horseshoe.shortExact_resolution_cocomplex_X hS) n

/-- The long exact sequence of right derived functors is exact at `RⁿF(A″)`: the sequence
`RⁿF(A) ⟶ RⁿF(A″) ⟶ Rⁿ⁺¹F(A′)` is exact (Tôhoku §2.1, p. 21, and §2.3, p. 24). -/
theorem rightDerived_map_g_δ_exact (hS : S.ShortExact) (n : ℕ) :
    (ShortComplex.mk ((F.rightDerived n).map S.g) (rightDerivedδ F hS n)
      (rightDerived_map_g_comp_δ F hS n)).Exact :=
  RightDerived.exact_map_g_δOfResolution F _ _ n

/-- The long exact sequence of right derived functors is exact at `Rⁿ⁺¹F(A′)`: the sequence
`RⁿF(A″) ⟶ Rⁿ⁺¹F(A′) ⟶ Rⁿ⁺¹F(A)` is exact (Tôhoku §2.1, p. 21, and §2.3, p. 24). -/
theorem rightDerivedδ_map_f_exact (hS : S.ShortExact) (n : ℕ) :
    (ShortComplex.mk (rightDerivedδ F hS n) ((F.rightDerived (n + 1)).map S.f)
      (rightDerivedδ_comp_map_f F hS n)).Exact :=
  RightDerived.exact_δOfResolution_map_f F _ _ n

/-- The long exact sequence of right derived functors starts with `0 ⟶ R⁰F(A′) ⟶ R⁰F(A)`:
`R⁰F` preserves the monomorphism of a short exact sequence. This is the exactness at `R⁰F(A′)`
of the sequence (2.1.1) for the cohomological functor `RF`, whose components of negative degree
are zero (Tôhoku §2.3, p. 24). -/
theorem mono_rightDerived_zero_map_f (hS : S.ShortExact) : Mono ((F.rightDerived 0).map S.f) :=
  RightDerived.mono_map_f_zero_of_resolution F _
    (Horseshoe.shortExact_resolution_cocomplex_X hS)

/-- The connecting morphisms of a split short exact sequence are zero: `Rⁿ⁺¹F(A′) ⟶ Rⁿ⁺¹F(A)`
is a split monomorphism, and its composite with the connecting morphism is zero. -/
theorem rightDerivedδ_eq_zero_of_splitting (hS : S.ShortExact) (s : S.Splitting) (n : ℕ) :
    rightDerivedδ F hS n = 0 := by
  have h : rightDerivedδ F hS n ≫ (F.rightDerived (n + 1)).map S.f ≫
      (F.rightDerived (n + 1)).map s.r = rightDerivedδ F hS n := by
    rw [← Functor.map_comp, s.f_r, CategoryTheory.Functor.map_id, comp_id]
  rw [← h, rightDerivedδ_comp_map_f_assoc, zero_comp]

/-- A natural transformation `α : F ⟶ G` of additive functors induces a morphism of ∂-functors
`RF ⟶ RG` (Tôhoku §2.1, p. 21): the natural transformations `RⁿF ⟶ RⁿG` commute with the
connecting morphisms. -/
theorem rightDerived_app_comp_δ {G : C ⥤ D} [G.Additive] (α : F ⟶ G) (hS : S.ShortExact)
    (n : ℕ) :
    (NatTrans.rightDerived α n).app S.X₃ ≫ rightDerivedδ G hS n =
      rightDerivedδ F hS n ≫ (NatTrans.rightDerived α (n + 1)).app S.X₁ :=
  RightDerived.δOfResolution_natTrans F α _ _ n

end ProjectEpisteme
