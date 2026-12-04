/-
Copyright (c) 2026 Masahiko G. Yamada. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Algebra.Homology.HomologicalComplexAbelian
public import Mathlib.Algebra.Homology.HomologySequenceLemmas
public import ProjectEpisteme.Abelian.RightDerived.Additive
public import ProjectEpisteme.Abelian.RightDerived.Horseshoe

/-!
# The long exact sequence of right derived functors, computed from a resolution

Library layer of the Abelian track: the connecting morphisms of the right derived functors of an
additive functor, computed from a resolution of a short exact sequence by a short exact sequence
of injective resolutions, and the proof that they do not depend on that resolution.

Source: A. Grothendieck, "Sur quelques points d'algèbre homologique", Tôhoku Math. J. 9 (1957),
in the English translation of M. Barr, "Some aspects of homological algebra", §2.1, pp. 20–21
(∂-functors, exact ∂-functors) and §2.3, pp. 24–25 (`RF = (RⁱF)` is a cohomological functor;
the source refers to Cartan–Eilenberg, Chapter V, for the proof). On p. 25 the source says, of
the similar connecting morphisms of the partial derived functors of a bifunctor, that the
morphism does not depend on the choice of the resolution and that it commutes with the
homomorphisms of exact sequences. `RightDerived.δOfResolution_eq` and
`RightDerived.δOfResolution_naturality` are these two statements for `RⁱF`.

## Setting

`F : C ⥤ D` is an additive functor between abelian categories; no exactness is assumed. A short
exact sequence `0 ⟶ A′ ⟶ A ⟶ A″ ⟶ 0` is a short complex `S` with `A′ = S.X₁`, `A = S.X₂`,
`A″ = S.X₃`. The data from which the connecting morphism is computed is

* `R : InjectiveResolution S`, an injective resolution of `S` in the abelian category
  `ShortComplex C`, and
* `hR : ∀ n, (R.cocomplex.X n).ShortExact`: its terms are short exact sequences.

The three complexes of the terms of `R` are injective resolutions `RightDerived.resolution₁ R`,
`RightDerived.resolution₂ R`, `RightDerived.resolution₃ R` of `S.X₁`, `S.X₂`, `S.X₃`, and they
form a short complex of cochain complexes `RightDerived.cochainShortComplex R.cocomplex`, which
is short exact and splits in every degree, because the terms of `resolution₁ R` are injective.
An additive functor keeps it short exact (`RightDerived.shortExact_mapCochainShortComplex`).
`Horseshoe.resolution` gives such an `R` when `S` is short exact and `C` has enough injectives.

## Main declarations

* `mapInjectiveResolution`: an additive functor that preserves homology and injective objects
  maps injective resolutions to injective resolutions.
* `RightDerived.δOfResolution F R hR n : RⁿF(S.X₃) ⟶ Rⁿ⁺¹F(S.X₁)`: the connecting morphism of
  the homology sequence of `F(I₁) ⟶ F(I₂) ⟶ F(I₃)`, transported along mathlib's isomorphisms
  `InjectiveResolution.isoRightDerivedObj`.
* `RightDerived.δOfResolution_naturality`: a morphism `φ : S ⟶ T` commutes with the connecting
  morphisms computed from any resolutions `R` of `S` and `R'` of `T`. The morphism of
  resolutions is mathlib's `InjectiveResolution.desc φ R' R` in the category `ShortComplex C`:
  it is a morphism of complexes of short complexes, so its three components commute with the
  morphisms `I₁ ⟶ I₂ ⟶ I₃` on the nose, and no homotopy is needed.
* `RightDerived.δOfResolution_eq`: the connecting morphism does not depend on `R`.
* `RightDerived.exact_map_of_resolution`, `RightDerived.exact_map_g_δOfResolution`,
  `RightDerived.exact_δOfResolution_map_f`, `RightDerived.mono_map_f_zero_of_resolution`: the
  long sequence is exact, and it starts with a monomorphism.
* `RightDerived.δOfResolution_natTrans`: a natural transformation `F ⟶ G` commutes with the
  connecting morphisms.

## Direction and sign

`δOfResolution F R hR n` goes from `RⁿF(S.X₃)`, the quotient, to `Rⁿ⁺¹F(S.X₁)`, the subobject.
It is mathlib's `CategoryTheory.ShortComplex.ShortExact.δ`, the connecting morphism of the
snake lemma, with no sign: by `CategoryTheory.ShortComplex.ShortExact.δ_eq`, if `x₃` is a
cocycle of `F(I₃)` of degree `n`, `x₂` lifts it to `F(I₂)` and `x₁` in `F(I₁)` of degree `n + 1`
maps to the coboundary of `x₂`, then `δ` sends the class of `x₃` to the class of `x₁`.

## Size, choice and computability

The objects and the morphisms of `C` and of `D` are in separate universes.
`mapInjectiveResolution`, the three resolutions, `RightDerived.splittingOfShortExact` and
`RightDerived.δOfResolution` are noncomputable. `RightDerived.splittingOfShortExact` chooses a
retraction of a monomorphism from an injective object, `F.rightDerived n` uses the injective
resolutions chosen by `HasInjectiveResolutions C`, and homology uses mathlib's chosen kernels and
cokernels, so the declarations depend on `Classical.choice`.
-/

@[expose] public section

namespace ProjectEpisteme

open CategoryTheory Category Limits

universe v v' u u'

variable {C : Type u} [Category.{v} C] [Abelian C] {D : Type u'} [Category.{v'} D] [Abelian D]

/-- Three commutative squares in a row compose to a commutative rectangle. -/
private theorem comp_eq_comp_of_squares {E : Type*} [Category E] {A A' B B' X X' Y Y' : E}
    {a : A ⟶ A'} {i : A ⟶ B} {i' : A' ⟶ B'} {b : B ⟶ B'} {d : B ⟶ X} {d' : B' ⟶ X'}
    {x : X ⟶ X'} {j : X ⟶ Y} {j' : X' ⟶ Y'} {y : Y ⟶ Y'} (h₁ : a ≫ i' = i ≫ b)
    (h₂ : d ≫ x = b ≫ d') (h₃ : j ≫ y = x ≫ j') : a ≫ i' ≫ d' ≫ j' = (i ≫ d ≫ j) ≫ y := by
  rw [reassoc_of% h₁, ← reassoc_of% h₂, ← h₃]
  simp only [assoc]

/-- A commutative square, conjugated by isomorphisms at its four corners. -/
private theorem conj_comp_eq_conj_comp {E : Type*} [Category E] {A A' B B' X X' Y Y' : E}
    {p : A ≅ B} {q : A' ≅ B'} {r : Y ≅ X} {t : Y' ≅ X'} {b : B ⟶ B'} {d : B ⟶ X}
    {d' : B' ⟶ X'} {x : X ⟶ X'} (h : d ≫ x = b ≫ d') :
    (p.hom ≫ b ≫ q.inv) ≫ q.hom ≫ d' ≫ t.inv = (p.hom ≫ d ≫ r.inv) ≫ r.hom ≫ x ≫ t.inv := by
  simp only [assoc, Iso.inv_hom_id_assoc]
  rw [reassoc_of% h]

/-- A commutative square followed by a zero composite gives a zero composite. -/
private theorem comp_eq_zero_of_square_left {E : Type*} [Category E] [HasZeroMorphisms E]
    {A A' B B' X Y : E} {a : A ⟶ A'} {i : A ⟶ B} {i' : A' ⟶ B'} {b : B ⟶ B'} {d : B' ⟶ X}
    {j : X ⟶ Y} (h₁ : a ≫ i' = i ≫ b) (h₂ : b ≫ d = 0) : a ≫ i' ≫ d ≫ j = 0 := by
  rw [reassoc_of% h₁, reassoc_of% h₂, zero_comp, comp_zero]

/-- A zero composite followed by a commutative square gives a zero composite. -/
private theorem comp_eq_zero_of_square_right {E : Type*} [Category E] [HasZeroMorphisms E]
    {A B X X' Y Y' : E} {i : A ⟶ B} {d : B ⟶ X} {x : X ⟶ X'} {j : X ⟶ Y} {j' : X' ⟶ Y'}
    {y : Y ⟶ Y'} (h₂ : d ≫ x = 0) (h₃ : j ≫ y = x ≫ j') : (i ≫ d ≫ j) ≫ y = 0 := by
  rw [assoc, assoc, h₃, reassoc_of% h₂, zero_comp, comp_zero]

/-- An isomorphism at the end of a composite cancels against its inverse. -/
private theorem comp_comp_inv_comp_hom {E : Type*} [Category E] {A B X Y : E} (i : A ⟶ B)
    (d : B ⟶ X) (j : Y ≅ X) : (i ≫ d ≫ j.inv) ≫ j.hom = i ≫ d := by
  simp

/-- A morphism of `ℕ`-indexed cochain complexes that is a monomorphism in degree 0 induces a
monomorphism on the homology of degree 0, which is the object of cocycles of degree 0. -/
theorem mono_homologyMap_zero {K L : CochainComplex D ℕ} (φ : K ⟶ L) [Mono (φ.f 0)] :
    Mono (HomologicalComplex.homologyMap φ 0) := by
  have : Mono (HomologicalComplex.homologyMap φ 0 ≫ L.isoHomologyπ₀.inv) := by
    rw [CochainComplex.isoHomologyπ₀_inv_naturality]
    infer_instance
  exact mono_of_mono _ L.isoHomologyπ₀.inv

/-- The functor that sends a short complex to its first object is additive. -/
instance shortComplex_π₁_additive : (ShortComplex.π₁ : ShortComplex C ⥤ C).Additive where
  map_add := rfl

/-- The functor that sends a short complex to its second object is additive. -/
instance shortComplex_π₂_additive : (ShortComplex.π₂ : ShortComplex C ⥤ C).Additive where
  map_add := rfl

/-- The functor that sends a short complex to its third object is additive. -/
instance shortComplex_π₃_additive : (ShortComplex.π₃ : ShortComplex C ⥤ C).Additive where
  map_add := rfl

/-- An additive functor `G` that preserves homology and injective objects maps an injective
resolution of `Z` to an injective resolution of `G.obj Z`. This is the analogue for injective
resolutions of mathlib's `CategoryTheory.Functor.mapProjectiveResolution`. -/
noncomputable def mapInjectiveResolution (G : C ⥤ D) [G.Additive] [G.PreservesInjectiveObjects]
    [G.PreservesHomology] {Z : C} (I : InjectiveResolution Z) :
    InjectiveResolution (G.obj Z) where
  cocomplex := (G.mapHomologicalComplex _).obj I.cocomplex
  injective n := G.injective_obj_of_injective (I.injective n)
  ι := (HomologicalComplex.singleMapHomologicalComplex G _ 0).inv.app Z ≫
    (G.mapHomologicalComplex _).map I.ι
  quasiIso := inferInstance

/-- The augmentation of `mapInjectiveResolution G I` is, in degree 0, the image by `G` of the
augmentation of `I`. -/
theorem mapInjectiveResolution_ι_f_zero (G : C ⥤ D) [G.Additive] [G.PreservesInjectiveObjects]
    [G.PreservesHomology] {Z : C} (I : InjectiveResolution Z) :
    (mapInjectiveResolution G I).ι.f 0 = G.map (I.ι.f 0) := by
  simp [mapInjectiveResolution]

namespace RightDerived

/-- A cochain complex of short complexes, as a short complex of cochain complexes: the three
complexes of the first, second and third objects, with the morphisms between them. -/
def cochainShortComplex (K : CochainComplex (ShortComplex C) ℕ) :
    ShortComplex (CochainComplex C ℕ) :=
  ShortComplex.mk ((NatTrans.mapHomologicalComplex ShortComplex.π₁Toπ₂ _).app K)
    ((NatTrans.mapHomologicalComplex ShortComplex.π₂Toπ₃ _).app K) (by
      ext n
      exact (K.X n).zero)

/-- A morphism of cochain complexes of short complexes, as a morphism of short complexes of
cochain complexes. -/
def cochainShortComplexMap {K L : CochainComplex (ShortComplex C) ℕ} (ψ : K ⟶ L) :
    cochainShortComplex K ⟶ cochainShortComplex L where
  τ₁ := (ShortComplex.π₁.mapHomologicalComplex _).map ψ
  τ₂ := (ShortComplex.π₂.mapHomologicalComplex _).map ψ
  τ₃ := (ShortComplex.π₃.mapHomologicalComplex _).map ψ
  comm₁₂ := NatTrans.mapHomologicalComplex_naturality _ _
  comm₂₃ := NatTrans.mapHomologicalComplex_naturality _ _

section

variable {S T : ShortComplex C}

/-- The injective resolution of `S.X₁` formed by the first objects of the terms of an injective
resolution of the short complex `S`. -/
noncomputable def resolution₁ (R : InjectiveResolution S) : InjectiveResolution S.X₁ :=
  mapInjectiveResolution ShortComplex.π₁ R

/-- The injective resolution of `S.X₂` formed by the second objects of the terms of an injective
resolution of the short complex `S`. -/
noncomputable def resolution₂ (R : InjectiveResolution S) : InjectiveResolution S.X₂ :=
  mapInjectiveResolution ShortComplex.π₂ R

/-- The injective resolution of `S.X₃` formed by the third objects of the terms of an injective
resolution of the short complex `S`. -/
noncomputable def resolution₃ (R : InjectiveResolution S) : InjectiveResolution S.X₃ :=
  mapInjectiveResolution ShortComplex.π₃ R

/-- The augmentation of `resolution₁ R` in degree 0. -/
theorem resolution₁_ι_f_zero (R : InjectiveResolution S) :
    (resolution₁ R).ι.f 0 = (R.ι.f 0).τ₁ :=
  mapInjectiveResolution_ι_f_zero _ _

/-- The augmentation of `resolution₂ R` in degree 0. -/
theorem resolution₂_ι_f_zero (R : InjectiveResolution S) :
    (resolution₂ R).ι.f 0 = (R.ι.f 0).τ₂ :=
  mapInjectiveResolution_ι_f_zero _ _

/-- The augmentation of `resolution₃ R` in degree 0. -/
theorem resolution₃_ι_f_zero (R : InjectiveResolution S) :
    (resolution₃ R).ι.f 0 = (R.ι.f 0).τ₃ :=
  mapInjectiveResolution_ι_f_zero _ _

/-- A term of an injective resolution of a short complex splits when it is a short exact
sequence: its first object is injective. -/
noncomputable def splittingOfShortExact (R : InjectiveResolution S)
    (hR : ∀ n, (R.cocomplex.X n).ShortExact) (n : ℕ) : (R.cocomplex.X n).Splitting :=
  have : Injective (R.cocomplex.X n).X₁ :=
    ShortComplex.π₁.injective_obj_of_injective (R.injective n)
  (hR n).splittingOfInjective

variable (F : C ⥤ D) [F.Additive]

/-- The short complex of cochain complexes `F(I₁) ⟶ F(I₂) ⟶ F(I₃)` obtained by applying the
functor `F` to the three complexes of a cochain complex `K` of short complexes. -/
abbrev mapCochainShortComplex (K : CochainComplex (ShortComplex C) ℕ) :
    ShortComplex (CochainComplex D ℕ) :=
  (cochainShortComplex K).map (F.mapHomologicalComplex _)

/-- If the terms of an injective resolution `R` of a short complex are short exact sequences,
then an additive functor `F` maps the short exact sequence of injective resolutions
`I₁ ⟶ I₂ ⟶ I₃` to a short exact sequence of cochain complexes: in each degree the sequence
splits, and an additive functor preserves split short exact sequences. -/
theorem shortExact_mapCochainShortComplex (R : InjectiveResolution S)
    (hR : ∀ n, (R.cocomplex.X n).ShortExact) :
    (mapCochainShortComplex F R.cocomplex).ShortExact :=
  HomologicalComplex.shortExact_of_degreewise_shortExact _
    (fun n => ((splittingOfShortExact R hR n).map F).shortExact)

variable [HasInjectiveResolutions C]

/-- The connecting morphism `RⁿF(S.X₃) ⟶ Rⁿ⁺¹F(S.X₁)` computed from an injective resolution `R`
of the short complex `S` whose terms are short exact sequences: the connecting morphism of the
homology sequence of the short exact sequence of complexes `F(I₁) ⟶ F(I₂) ⟶ F(I₃)`, transported
along the isomorphisms `RⁿF(S.X₃) ≅ Hⁿ(F(I₃))` and `Rⁿ⁺¹F(S.X₁) ≅ Hⁿ⁺¹(F(I₁))`.
Tôhoku §2.3, p. 24, with the ∂-functors of §2.1, p. 20. -/
noncomputable def δOfResolution (R : InjectiveResolution S)
    (hR : ∀ n, (R.cocomplex.X n).ShortExact) (n : ℕ) :
    (F.rightDerived n).obj S.X₃ ⟶ (F.rightDerived (n + 1)).obj S.X₁ :=
  ((resolution₃ R).isoRightDerivedObj F n).hom ≫
    (shortExact_mapCochainShortComplex F R hR).δ n (n + 1) rfl ≫
      ((resolution₁ R).isoRightDerivedObj F (n + 1)).inv

/-- A morphism `φ : S ⟶ T` of short complexes commutes with the connecting morphisms computed
from resolutions `R` of `S` and `R'` of `T`, given a morphism `ψ` of complexes of short
complexes from `R` to `R'` that lifts `φ`. -/
theorem δOfResolution_naturality_of_hom (φ : S ⟶ T) (R : InjectiveResolution S)
    (R' : InjectiveResolution T) (hR : ∀ n, (R.cocomplex.X n).ShortExact)
    (hR' : ∀ n, (R'.cocomplex.X n).ShortExact) (ψ : R.cocomplex ⟶ R'.cocomplex)
    (hψ : R.ι.f 0 ≫ ψ.f 0 = φ ≫ R'.ι.f 0) (n : ℕ) :
    (F.rightDerived n).map φ.τ₃ ≫ δOfResolution F R' hR' n =
      δOfResolution F R hR n ≫ (F.rightDerived (n + 1)).map φ.τ₁ := by
  have h₃ := InjectiveResolution.isoRightDerivedObj_hom_naturality φ.τ₃ (resolution₃ R)
    (resolution₃ R') ((ShortComplex.π₃.mapHomologicalComplex _).map ψ) (by
      rw [resolution₃_ι_f_zero, resolution₃_ι_f_zero]
      exact congr(($hψ).τ₃)) F n
  have h₁ := InjectiveResolution.isoRightDerivedObj_inv_naturality φ.τ₁ (resolution₁ R)
    (resolution₁ R') ((ShortComplex.π₁.mapHomologicalComplex _).map ψ) (by
      rw [resolution₁_ι_f_zero, resolution₁_ι_f_zero]
      exact congr(($hψ).τ₁)) F (n + 1)
  have hδ := HomologicalComplex.HomologySequence.δ_naturality
    ((F.mapHomologicalComplex _).mapShortComplex.map (cochainShortComplexMap ψ))
    (shortExact_mapCochainShortComplex F R hR) (shortExact_mapCochainShortComplex F R' hR')
    n (n + 1) rfl
  exact comp_eq_comp_of_squares h₃ hδ h₁

/-- Axiom (i) of a ∂-functor (Tôhoku §2.1, p. 20), for the connecting morphisms computed from
resolutions: a morphism `φ : S ⟶ T` of short complexes commutes with the connecting morphisms
computed from any resolutions `R` of `S` and `R'` of `T`. Compare Tôhoku §2.3, p. 25: the
connecting morphism commutes with the homomorphisms of exact sequences. -/
theorem δOfResolution_naturality (φ : S ⟶ T) (R : InjectiveResolution S)
    (R' : InjectiveResolution T) (hR : ∀ n, (R.cocomplex.X n).ShortExact)
    (hR' : ∀ n, (R'.cocomplex.X n).ShortExact) (n : ℕ) :
    (F.rightDerived n).map φ.τ₃ ≫ δOfResolution F R' hR' n =
      δOfResolution F R hR n ≫ (F.rightDerived (n + 1)).map φ.τ₁ :=
  δOfResolution_naturality_of_hom F φ R R' hR hR' (InjectiveResolution.desc φ R' R)
    (InjectiveResolution.desc_commutes_zero φ R' R) n

/-- The connecting morphism does not depend on the resolution from which it is computed.
Compare Tôhoku §2.3, p. 25: the morphism does not depend on the choice of the resolution. -/
theorem δOfResolution_eq (R R' : InjectiveResolution S)
    (hR : ∀ n, (R.cocomplex.X n).ShortExact) (hR' : ∀ n, (R'.cocomplex.X n).ShortExact)
    (n : ℕ) : δOfResolution F R hR n = δOfResolution F R' hR' n := by
  simpa using (δOfResolution_naturality F (𝟙 S) R R' hR hR' n).symm

/-- A natural transformation `α : F ⟶ G` of additive functors commutes with the connecting
morphisms: the natural transformations `RⁿF ⟶ RⁿG` form a morphism of ∂-functors
(Tôhoku §2.1, p. 21). -/
theorem δOfResolution_natTrans {G : C ⥤ D} [G.Additive] (α : F ⟶ G)
    (R : InjectiveResolution S) (hR : ∀ n, (R.cocomplex.X n).ShortExact) (n : ℕ) :
    (NatTrans.rightDerived α n).app S.X₃ ≫ δOfResolution G R hR n =
      δOfResolution F R hR n ≫ (NatTrans.rightDerived α (n + 1)).app S.X₁ := by
  have hδ := HomologicalComplex.HomologySequence.δ_naturality
    ((cochainShortComplex R.cocomplex).mapNatTrans (NatTrans.mapHomologicalComplex α _))
    (shortExact_mapCochainShortComplex F R hR) (shortExact_mapCochainShortComplex G R hR)
    n (n + 1) rfl
  rw [InjectiveResolution.rightDerived_app_eq α (resolution₃ R) n,
    InjectiveResolution.rightDerived_app_eq α (resolution₁ R) (n + 1)]
  exact conj_comp_eq_conj_comp hδ

/-- The morphism `RⁿF(S.f)` is, through the isomorphisms `RⁿF(S.Xᵢ) ≅ Hⁿ(F(Iᵢ))`, the morphism
induced on homology by `F(I₁) ⟶ F(I₂)`. -/
theorem map_f_comp_iso (R : InjectiveResolution S) (n : ℕ) :
    (F.rightDerived n).map S.f ≫ ((resolution₂ R).isoRightDerivedObj F n).hom =
      ((resolution₁ R).isoRightDerivedObj F n).hom ≫
        HomologicalComplex.homologyMap (mapCochainShortComplex F R.cocomplex).f n :=
  InjectiveResolution.isoRightDerivedObj_hom_naturality S.f (resolution₁ R) (resolution₂ R)
    (cochainShortComplex R.cocomplex).f (by
      rw [resolution₁_ι_f_zero, resolution₂_ι_f_zero]
      exact (R.ι.f 0).comm₁₂) F n

/-- The form of `RightDerived.map_f_comp_iso` with the inverse isomorphisms. -/
theorem iso_inv_comp_map_f (R : InjectiveResolution S) (n : ℕ) :
    ((resolution₁ R).isoRightDerivedObj F n).inv ≫ (F.rightDerived n).map S.f =
      HomologicalComplex.homologyMap (mapCochainShortComplex F R.cocomplex).f n ≫
        ((resolution₂ R).isoRightDerivedObj F n).inv :=
  InjectiveResolution.isoRightDerivedObj_inv_naturality S.f (resolution₁ R) (resolution₂ R)
    (cochainShortComplex R.cocomplex).f (by
      rw [resolution₁_ι_f_zero, resolution₂_ι_f_zero]
      exact (R.ι.f 0).comm₁₂) F n

/-- The morphism `RⁿF(S.g)` is, through the isomorphisms `RⁿF(S.Xᵢ) ≅ Hⁿ(F(Iᵢ))`, the morphism
induced on homology by `F(I₂) ⟶ F(I₃)`. -/
theorem map_g_comp_iso (R : InjectiveResolution S) (n : ℕ) :
    (F.rightDerived n).map S.g ≫ ((resolution₃ R).isoRightDerivedObj F n).hom =
      ((resolution₂ R).isoRightDerivedObj F n).hom ≫
        HomologicalComplex.homologyMap (mapCochainShortComplex F R.cocomplex).g n :=
  InjectiveResolution.isoRightDerivedObj_hom_naturality S.g (resolution₂ R) (resolution₃ R)
    (cochainShortComplex R.cocomplex).g (by
      rw [resolution₂_ι_f_zero, resolution₃_ι_f_zero]
      exact (R.ι.f 0).comm₂₃) F n

/-- The morphism `δOfResolution F R hR n` is, through the isomorphisms
`RⁿF(S.Xᵢ) ≅ Hⁿ(F(Iᵢ))`, the connecting morphism of the homology sequence of
`F(I₁) ⟶ F(I₂) ⟶ F(I₃)`. -/
theorem δOfResolution_comp_iso (R : InjectiveResolution S)
    (hR : ∀ n, (R.cocomplex.X n).ShortExact) (n : ℕ) :
    δOfResolution F R hR n ≫ ((resolution₁ R).isoRightDerivedObj F (n + 1)).hom =
      ((resolution₃ R).isoRightDerivedObj F n).hom ≫
        (shortExact_mapCochainShortComplex F R hR).δ n (n + 1) rfl :=
  comp_comp_inv_comp_hom _ _ _

/-- Axiom (ii) of a ∂-functor at `RⁿF(S.X₃)` (Tôhoku §2.1, pp. 20–21), for the connecting
morphism computed from a resolution: the composite `RⁿF(S.X₂) ⟶ RⁿF(S.X₃) ⟶ Rⁿ⁺¹F(S.X₁)` is
zero. -/
theorem map_g_comp_δOfResolution (R : InjectiveResolution S)
    (hR : ∀ n, (R.cocomplex.X n).ShortExact) (n : ℕ) :
    (F.rightDerived n).map S.g ≫ δOfResolution F R hR n = 0 :=
  comp_eq_zero_of_square_left (map_g_comp_iso F R n)
    ((shortExact_mapCochainShortComplex F R hR).comp_δ n (n + 1) rfl)

/-- Axiom (ii) of a ∂-functor at `Rⁿ⁺¹F(S.X₁)` (Tôhoku §2.1, pp. 20–21), for the connecting
morphism computed from a resolution: the composite `RⁿF(S.X₃) ⟶ Rⁿ⁺¹F(S.X₁) ⟶ Rⁿ⁺¹F(S.X₂)` is
zero. -/
theorem δOfResolution_comp_map_f (R : InjectiveResolution S)
    (hR : ∀ n, (R.cocomplex.X n).ShortExact) (n : ℕ) :
    δOfResolution F R hR n ≫ (F.rightDerived (n + 1)).map S.f = 0 :=
  comp_eq_zero_of_square_right
    ((shortExact_mapCochainShortComplex F R hR).δ_comp n (n + 1) rfl)
    (iso_inv_comp_map_f F R (n + 1))

/-- The long sequence is exact at `RⁿF(S.X₂)`, for a short complex `S` that has an injective
resolution whose terms are short exact sequences. Tôhoku §2.1, p. 21, and §2.3, p. 24. -/
theorem exact_map_of_resolution (R : InjectiveResolution S)
    (hR : ∀ n, (R.cocomplex.X n).ShortExact) (n : ℕ) : (S.map (F.rightDerived n)).Exact :=
  ShortComplex.exact_of_iso
    (ShortComplex.isoMk ((resolution₁ R).isoRightDerivedObj F n)
      ((resolution₂ R).isoRightDerivedObj F n) ((resolution₃ R).isoRightDerivedObj F n)
      (map_f_comp_iso F R n).symm (map_g_comp_iso F R n).symm).symm
    ((shortExact_mapCochainShortComplex F R hR).homology_exact₂ n)

/-- The long sequence is exact at `RⁿF(S.X₃)`, with the connecting morphism computed from a
resolution. Tôhoku §2.1, p. 21, and §2.3, p. 24. -/
theorem exact_map_g_δOfResolution (R : InjectiveResolution S)
    (hR : ∀ n, (R.cocomplex.X n).ShortExact) (n : ℕ) :
    (ShortComplex.mk ((F.rightDerived n).map S.g) (δOfResolution F R hR n)
      (map_g_comp_δOfResolution F R hR n)).Exact :=
  ShortComplex.exact_of_iso
    (ShortComplex.isoMk ((resolution₂ R).isoRightDerivedObj F n)
      ((resolution₃ R).isoRightDerivedObj F n) ((resolution₁ R).isoRightDerivedObj F (n + 1))
      (map_g_comp_iso F R n).symm (δOfResolution_comp_iso F R hR n).symm).symm
    ((shortExact_mapCochainShortComplex F R hR).homology_exact₃ n (n + 1) rfl)

/-- The long sequence is exact at `Rⁿ⁺¹F(S.X₁)`, with the connecting morphism computed from a
resolution. Tôhoku §2.1, p. 21, and §2.3, p. 24. -/
theorem exact_δOfResolution_map_f (R : InjectiveResolution S)
    (hR : ∀ n, (R.cocomplex.X n).ShortExact) (n : ℕ) :
    (ShortComplex.mk (δOfResolution F R hR n) ((F.rightDerived (n + 1)).map S.f)
      (δOfResolution_comp_map_f F R hR n)).Exact :=
  ShortComplex.exact_of_iso
    (ShortComplex.isoMk ((resolution₃ R).isoRightDerivedObj F n)
      ((resolution₁ R).isoRightDerivedObj F (n + 1))
      ((resolution₂ R).isoRightDerivedObj F (n + 1))
      (δOfResolution_comp_iso F R hR n).symm (map_f_comp_iso F R (n + 1)).symm).symm
    ((shortExact_mapCochainShortComplex F R hR).homology_exact₁ n (n + 1) rfl)

/-- The long sequence starts with a monomorphism `R⁰F(S.X₁) ⟶ R⁰F(S.X₂)`, for a short complex
`S` that has an injective resolution whose terms are short exact sequences: `F(I₁) ⟶ F(I₂)` is
a split monomorphism in degree 0, and `H⁰` is the object of cocycles of degree 0. -/
theorem mono_map_f_zero_of_resolution (R : InjectiveResolution S)
    (hR : ∀ n, (R.cocomplex.X n).ShortExact) : Mono ((F.rightDerived 0).map S.f) := by
  have : Mono ((mapCochainShortComplex F R.cocomplex).f.f 0) :=
    ((splittingOfShortExact R hR 0).map F).mono_f
  have h : Mono (((resolution₁ R).isoRightDerivedObj F 0).hom ≫
      HomologicalComplex.homologyMap (mapCochainShortComplex F R.cocomplex).f 0) :=
    @mono_comp _ _ _ _ _ _ inferInstance _ (mono_homologyMap_zero _)
  have : Mono ((F.rightDerived 0).map S.f ≫ ((resolution₂ R).isoRightDerivedObj F 0).hom) := by
    rw [map_f_comp_iso]
    exact h
  exact mono_of_mono _ ((resolution₂ R).isoRightDerivedObj F 0).hom

end

end RightDerived

end ProjectEpisteme
