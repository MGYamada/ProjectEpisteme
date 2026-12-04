/-
Copyright (c) 2026 Masahiko G. Yamada. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import ProjectEpisteme.Abelian.RightDerived.LongExactSequence

/-!
# The connecting morphism, computed from a short exact sequence of injective resolutions

Library layer of the Abelian track: the connecting morphisms of the right derived functors,
computed from three injective resolutions that form a short exact sequence of complexes.

Source: A. Grothendieck, "Sur quelques points d'algèbre homologique", Tôhoku Math. J. 9 (1957),
in the English translation of M. Barr, "Some aspects of homological algebra", §2.3, pp. 24–25.
The source defines `RⁱF(A) = Hⁱ(F(C(A)))` for an injective resolution `C(A)` of `A` (p. 24), and
says of the similar connecting morphisms of the partial derived functors of a bifunctor that the
morphism does not depend on the choice of the resolution (p. 25).

`ProjectEpisteme/Abelian/RightDerived/LongExactSequence.lean` defines the connecting morphism
`rightDerivedδ F hS n` from one resolution, the horseshoe resolution, and shows that every
injective resolution of `S` in the category of short complexes with short exact terms computes
it. This file restates that with data in `C` alone.

## Main declarations

* `InjectiveResolutionSequence S`: injective resolutions `I₁`, `I₂`, `I₃` of `S.X₁`, `S.X₂`,
  `S.X₃` and morphisms of complexes `I₁ ⟶ I₂ ⟶ I₃` over `S.f` and `S.g` that form a short exact
  sequence of cochain complexes.
* `InjectiveResolutionSequence.ofShortExact`: the horseshoe lemma in its usual form. A short
  exact sequence in an abelian category with enough injectives has one.
* `InjectiveResolutionSequence.resolution`: such a sequence is an injective resolution of `S` in
  the category of short complexes, with short exact terms;
  `InjectiveResolutionSequence.ofResolution` is the converse.
* `InjectiveResolutionSequence.shortExact_map`: an additive functor `F` maps the sequence to a
  short exact sequence of cochain complexes `F(I₁) ⟶ F(I₂) ⟶ F(I₃)`.
* `rightDerivedδ_eq_of_injectiveResolutionSequence`: for every `E : InjectiveResolutionSequence S`,
  `rightDerivedδ F hS n` is the connecting morphism `Hⁿ(F(I₃)) ⟶ Hⁿ⁺¹(F(I₁))` of the homology
  sequence, mathlib's `CategoryTheory.ShortComplex.ShortExact.δ`, transported along mathlib's
  isomorphisms `InjectiveResolution.isoRightDerivedObj`. A concrete example evaluates the
  connecting morphism with this statement.

## Direction and sign

As in `ProjectEpisteme/Abelian/RightDerived/LongExactSequence.lean`: the connecting morphism
goes from `RⁿF(S.X₃)` to `Rⁿ⁺¹F(S.X₁)`, and it is the connecting morphism of the snake lemma,
with no sign.

## Size, choice and computability

The objects and the morphisms of `C` and of `D` are in separate universes.
`InjectiveResolutionSequence S` is a structure of data in the universe of the morphisms and
objects of `C`. `InjectiveResolutionSequence.splitting`, `resolutionι`, `resolution`,
`ofResolution`, `ofShortExact` and `δ` are noncomputable: they use a chosen retraction of a
monomorphism from an injective object, the injective objects chosen by `EnoughInjectives C`,
the injective resolutions chosen by mathlib's `CategoryTheory.Functor.rightDerived`, and
mathlib's chosen kernels and cokernels, so they depend on `Classical.choice`.
-/

@[expose] public section

namespace ProjectEpisteme

open CategoryTheory Category Limits

universe v v' u u'

variable {C : Type u} [Category.{v} C] [Abelian C] {D : Type u'} [Category.{v'} D] [Abelian D]

/-- If a square with identities on two opposite sides commutes, the other two sides are
equal. -/
private theorem eq_of_comp_eq_comp_of_eq_id {E : Type*} [Category E] {A B : E} {a : A ⟶ A}
    {p q : A ⟶ B} {m : B ⟶ B} (h : a ≫ q = p ≫ m) (ha : a = 𝟙 A) (hm : m = 𝟙 B) : q = p := by
  rw [ha, hm, id_comp, comp_id] at h
  exact h

/-- Composites of three equal morphisms are equal. -/
private theorem comp_comp_congr {E : Type*} [Category E] {A B X Y : E} {a a' : A ⟶ B}
    {b b' : B ⟶ X} {c c' : X ⟶ Y} (ha : a = a') (hb : b = b') (hc : c = c') :
    a ≫ b ≫ c = a' ≫ b' ≫ c' := by
  rw [ha, hb, hc]

/-- A short complex in the category of short complexes of an abelian category is exact when the
three short complexes of its first, second and third objects are exact: the functors to the
three objects preserve homology, and a short complex whose three objects are zero is zero. -/
theorem shortComplex_exact_of_exact_map_π (T : ShortComplex (ShortComplex C))
    (h₁ : (T.map ShortComplex.π₁).Exact) (h₂ : (T.map ShortComplex.π₂).Exact)
    (h₃ : (T.map ShortComplex.π₃).Exact) : T.Exact := by
  rw [ShortComplex.exact_iff_isZero_homology] at h₁ h₂ h₃ ⊢
  rw [IsZero.iff_id_eq_zero]
  ext
  · exact (h₁.of_iso (T.mapHomologyIso ShortComplex.π₁).symm).eq_of_src _ _
  · exact (h₂.of_iso (T.mapHomologyIso ShortComplex.π₂).symm).eq_of_src _ _
  · exact (h₃.of_iso (T.mapHomologyIso ShortComplex.π₃).symm).eq_of_src _ _

/-- A short exact sequence of injective resolutions over a short complex `S`: injective
resolutions of the three objects of `S`, and morphisms of complexes over `S.f` and `S.g` that
form a short exact sequence of cochain complexes. For a short exact sequence `S` this is the
data that the horseshoe lemma provides (Tôhoku §2.3, p. 24, with Cartan–Eilenberg,
Chapter V). -/
structure InjectiveResolutionSequence (S : ShortComplex C) where
  /-- The injective resolution of `S.X₁`. -/
  I₁ : InjectiveResolution S.X₁
  /-- The injective resolution of `S.X₂`. -/
  I₂ : InjectiveResolution S.X₂
  /-- The injective resolution of `S.X₃`. -/
  I₃ : InjectiveResolution S.X₃
  /-- The morphism of complexes `I₁ ⟶ I₂`. -/
  f : I₁.cocomplex ⟶ I₂.cocomplex
  /-- The morphism of complexes `I₂ ⟶ I₃`. -/
  g : I₂.cocomplex ⟶ I₃.cocomplex
  /-- The composite `I₁ ⟶ I₂ ⟶ I₃` is zero. -/
  zero : f ≫ g = 0
  /-- `I₁ ⟶ I₂ ⟶ I₃` is a short exact sequence of cochain complexes. -/
  shortExact : (ShortComplex.mk f g zero).ShortExact
  /-- `I₁ ⟶ I₂` lifts `S.f`: the square with the augmentations commutes. -/
  ι_f : I₁.ι.f 0 ≫ f.f 0 = S.f ≫ I₂.ι.f 0
  /-- `I₂ ⟶ I₃` lifts `S.g`: the square with the augmentations commutes. -/
  ι_g : I₂.ι.f 0 ≫ g.f 0 = S.g ≫ I₃.ι.f 0

namespace InjectiveResolutionSequence

variable {S : ShortComplex C} (E : InjectiveResolutionSequence S)

/-- The short complex of cochain complexes `I₁ ⟶ I₂ ⟶ I₃`. -/
abbrev shortComplex : ShortComplex (CochainComplex C ℕ) :=
  ShortComplex.mk E.f E.g E.zero

/-- The cochain complex of short complexes whose term of degree `n` is the short complex
`I₁ⁿ ⟶ I₂ⁿ ⟶ I₃ⁿ`. -/
def cocomplex : CochainComplex (ShortComplex C) ℕ where
  X n := ShortComplex.mk (E.f.f n) (E.g.f n) (by
    rw [← HomologicalComplex.comp_f, E.zero, HomologicalComplex.zero_f])
  d i j :=
    { τ₁ := E.I₁.cocomplex.d i j
      τ₂ := E.I₂.cocomplex.d i j
      τ₃ := E.I₃.cocomplex.d i j
      comm₁₂ := (E.f.comm i j).symm
      comm₂₃ := (E.g.comm i j).symm }
  shape i j h := by
    ext
    · exact E.I₁.cocomplex.shape i j h
    · exact E.I₂.cocomplex.shape i j h
    · exact E.I₃.cocomplex.shape i j h
  d_comp_d' i j k _ _ := by
    ext
    · exact E.I₁.cocomplex.d_comp_d i j k
    · exact E.I₂.cocomplex.d_comp_d i j k
    · exact E.I₃.cocomplex.d_comp_d i j k

/-- The terms `I₁ⁿ ⟶ I₂ⁿ ⟶ I₃ⁿ` are short exact sequences. -/
theorem shortExact_cocomplex_X (n : ℕ) : (E.cocomplex.X n).ShortExact :=
  (HomologicalComplex.shortExact_iff_degreewise_shortExact E.shortComplex).1 E.shortExact n

/-- The short exact sequence `I₁ⁿ ⟶ I₂ⁿ ⟶ I₃ⁿ` splits, because `I₁ⁿ` is injective. -/
noncomputable def splitting (n : ℕ) : (E.cocomplex.X n).Splitting :=
  have : Injective (E.cocomplex.X n).X₁ := E.I₁.injective n
  (E.shortExact_cocomplex_X n).splittingOfInjective

/-- The terms `I₁ⁿ ⟶ I₂ⁿ ⟶ I₃ⁿ` are injective objects of the category of short complexes. -/
instance injective_cocomplex_X (n : ℕ) : Injective (E.cocomplex.X n) :=
  have : Injective (E.cocomplex.X n).X₁ := E.I₁.injective n
  have : Injective (E.cocomplex.X n).X₃ := E.I₃.injective n
  injective_shortComplex_of_splitting (E.splitting n)

/-- The morphism of short complexes from `S` to `I₁⁰ ⟶ I₂⁰ ⟶ I₃⁰` given by the three
augmentations. -/
def ι₀ : S ⟶ E.cocomplex.X 0 where
  τ₁ := E.I₁.ι.f 0
  τ₂ := E.I₂.ι.f 0
  τ₃ := E.I₃.ι.f 0
  comm₁₂ := E.ι_f
  comm₂₃ := E.ι_g

/-- The composite of the augmentation and the first differential is zero. -/
theorem ι₀_comp_d : E.ι₀ ≫ E.cocomplex.d 0 1 = 0 := by
  ext
  · exact E.I₁.ι_f_zero_comp_complex_d
  · exact E.I₂.ι_f_zero_comp_complex_d
  · exact E.I₃.ι_f_zero_comp_complex_d

/-- The augmentation is a monomorphism of short complexes. -/
instance mono_ι₀ : Mono E.ι₀ :=
  have : Mono E.ι₀.τ₁ := inferInstanceAs (Mono (E.I₁.ι.f 0))
  have : Mono E.ι₀.τ₂ := inferInstanceAs (Mono (E.I₂.ι.f 0))
  have : Mono E.ι₀.τ₃ := inferInstanceAs (Mono (E.I₃.ι.f 0))
  shortComplex_mono_of_mono_τ E.ι₀

/-- The augmentation, as a morphism of cochain complexes of short complexes from `S` in
degree 0. -/
noncomputable def resolutionι :
    (CochainComplex.single₀ (ShortComplex C)).obj S ⟶ E.cocomplex :=
  (CochainComplex.fromSingle₀Equiv _ _).symm ⟨E.ι₀, E.ι₀_comp_d⟩

/-- The component of degree 0 of the augmentation. -/
theorem resolutionι_f_zero : E.resolutionι.f 0 = E.ι₀ :=
  CochainComplex.fromSingle₀Equiv_symm_apply_f_zero _ _

/-- A short exact sequence of injective resolutions over `S` is an injective resolution of `S`
in the category of short complexes. Its terms are short exact sequences
(`InjectiveResolutionSequence.shortExact_resolution_cocomplex_X`). -/
noncomputable def resolution : InjectiveResolution S where
  cocomplex := E.cocomplex
  ι := E.resolutionι
  quasiIso := ⟨fun n => by
    cases n with
    | zero =>
      rw [CochainComplex.quasiIsoAt₀_iff,
        ShortComplex.quasiIso_iff_of_zeros _ rfl rfl (E.cocomplex.shape 0 0 (by simp))]
      refine (ShortComplex.exact_and_mono_f_iff_of_iso ?_).2
        ⟨shortComplex_exact_of_exact_map_π
          (ShortComplex.mk E.ι₀ (E.cocomplex.d 0 1) E.ι₀_comp_d) E.I₁.exact₀ E.I₂.exact₀
          E.I₃.exact₀, E.mono_ι₀⟩
      exact ShortComplex.isoMk (Iso.refl _) (Iso.refl _) (Iso.refl _)
        ((id_comp _).trans (E.resolutionι_f_zero.symm.trans (comp_id _).symm))
        ((id_comp _).trans (comp_id _).symm)
    | succ n =>
      rw [quasiIsoAt_iff_exactAt]
      · rw [HomologicalComplex.exactAt_iff' _ n (n + 1) (n + 1 + 1) (by simp) (by simp)]
        exact shortComplex_exact_of_exact_map_π _ (E.I₁.exact_succ n) (E.I₂.exact_succ n)
          (E.I₃.exact_succ n)
      · apply CochainComplex.exactAt_succ_single_obj⟩

/-- The terms of `E.resolution` are short exact sequences. -/
theorem shortExact_resolution_cocomplex_X (n : ℕ) :
    (E.resolution.cocomplex.X n).ShortExact :=
  E.shortExact_cocomplex_X n

/-- An injective resolution of `S` in the category of short complexes whose terms are short
exact sequences gives a short exact sequence of injective resolutions over `S`. -/
noncomputable def ofResolution (R : InjectiveResolution S)
    (hR : ∀ n, (R.cocomplex.X n).ShortExact) : InjectiveResolutionSequence S where
  I₁ := RightDerived.resolution₁ R
  I₂ := RightDerived.resolution₂ R
  I₃ := RightDerived.resolution₃ R
  f := (RightDerived.cochainShortComplex R.cocomplex).f
  g := (RightDerived.cochainShortComplex R.cocomplex).g
  zero := (RightDerived.cochainShortComplex R.cocomplex).zero
  shortExact := HomologicalComplex.shortExact_of_degreewise_shortExact _ hR
  ι_f := by
    rw [RightDerived.resolution₁_ι_f_zero, RightDerived.resolution₂_ι_f_zero]
    exact (R.ι.f 0).comm₁₂
  ι_g := by
    rw [RightDerived.resolution₂_ι_f_zero, RightDerived.resolution₃_ι_f_zero]
    exact (R.ι.f 0).comm₂₃

/-- The horseshoe lemma (Tôhoku §2.3, p. 24, with Cartan–Eilenberg, Chapter V): a short exact
sequence in an abelian category with enough injectives has injective resolutions of its three
objects that form a short exact sequence of complexes over it. -/
noncomputable def ofShortExact [EnoughInjectives C] (hS : S.ShortExact) :
    InjectiveResolutionSequence S :=
  ofResolution (Horseshoe.resolution hS) (Horseshoe.shortExact_resolution_cocomplex_X hS)

variable (F : C ⥤ D) [F.Additive]

/-- An additive functor `F` maps a short exact sequence of injective resolutions to a short
exact sequence of cochain complexes `F(I₁) ⟶ F(I₂) ⟶ F(I₃)`: the sequence splits in each
degree. No exactness of `F` is used. -/
theorem shortExact_map : (E.shortComplex.map (F.mapHomologicalComplex _)).ShortExact :=
  HomologicalComplex.shortExact_of_degreewise_shortExact _
    (fun n => ((E.splitting n).map F).shortExact)

variable [HasInjectiveResolutions C]

/-- The connecting morphism `RⁿF(S.X₃) ⟶ Rⁿ⁺¹F(S.X₁)` computed from a short exact sequence of
injective resolutions over `S`: the connecting morphism of the homology sequence of
`F(I₁) ⟶ F(I₂) ⟶ F(I₃)`, transported along the isomorphisms `RⁿF(S.X₃) ≅ Hⁿ(F(I₃))` and
`Rⁿ⁺¹F(S.X₁) ≅ Hⁿ⁺¹(F(I₁))`. -/
noncomputable def δ (n : ℕ) : (F.rightDerived n).obj S.X₃ ⟶ (F.rightDerived (n + 1)).obj S.X₁ :=
  (E.I₃.isoRightDerivedObj F n).hom ≫ (E.shortExact_map F).δ n (n + 1) rfl ≫
    (E.I₁.isoRightDerivedObj F (n + 1)).inv

/-- The isomorphism `RⁿF(S.X₃) ≅ Hⁿ(F(I₃))` of the third resolution of `E.resolution` is the one
of `E.I₃`: the two resolutions have the same complex and the same augmentation in degree 0. -/
theorem isoRightDerivedObj_resolution₃ (n : ℕ) :
    (RightDerived.resolution₃ E.resolution).isoRightDerivedObj F n =
      E.I₃.isoRightDerivedObj F n :=
  Iso.ext (eq_of_comp_eq_comp_of_eq_id
    (InjectiveResolution.isoRightDerivedObj_hom_naturality (𝟙 S.X₃) E.I₃
      (RightDerived.resolution₃ E.resolution) (𝟙 E.I₃.cocomplex) (by
        rw [RightDerived.resolution₃_ι_f_zero]
        exact (comp_id _).trans
          ((id_comp _).trans congr(($(E.resolutionι_f_zero)).τ₃)).symm) F n)
    ((F.rightDerived n).map_id S.X₃)
    ((F.mapHomologicalComplex _ ⋙ HomologicalComplex.homologyFunctor D _ n).map_id
      E.I₃.cocomplex))

/-- The isomorphism `RⁿF(S.X₁) ≅ Hⁿ(F(I₁))` of the first resolution of `E.resolution` is the one
of `E.I₁`: the two resolutions have the same complex and the same augmentation in degree 0. -/
theorem isoRightDerivedObj_resolution₁ (n : ℕ) :
    (RightDerived.resolution₁ E.resolution).isoRightDerivedObj F n =
      E.I₁.isoRightDerivedObj F n :=
  Iso.ext (eq_of_comp_eq_comp_of_eq_id
    (InjectiveResolution.isoRightDerivedObj_hom_naturality (𝟙 S.X₁) E.I₁
      (RightDerived.resolution₁ E.resolution) (𝟙 E.I₁.cocomplex) (by
        rw [RightDerived.resolution₁_ι_f_zero]
        exact (comp_id _).trans
          ((id_comp _).trans congr(($(E.resolutionι_f_zero)).τ₁)).symm) F n)
    ((F.rightDerived n).map_id S.X₁)
    ((F.mapHomologicalComplex _ ⋙ HomologicalComplex.homologyFunctor D _ n).map_id
      E.I₁.cocomplex))

/-- The connecting morphism computed from the resolution `E.resolution` in the category of short
complexes is the connecting morphism `E.δ F n` computed from the three resolutions. -/
theorem δOfResolution_resolution (n : ℕ) :
    RightDerived.δOfResolution F E.resolution E.shortExact_resolution_cocomplex_X n =
      E.δ F n :=
  comp_comp_congr (congrArg Iso.hom (E.isoRightDerivedObj_resolution₃ F n)) rfl
    (congrArg Iso.inv (E.isoRightDerivedObj_resolution₁ F (n + 1)))

end InjectiveResolutionSequence

variable [EnoughInjectives C] (F : C ⥤ D) [F.Additive] {S : ShortComplex C}

/-- The connecting morphism of the right derived functors is computed from every short exact
sequence of injective resolutions `I₁ ⟶ I₂ ⟶ I₃` over the short exact sequence `S`: it is the
connecting morphism `Hⁿ(F(I₃)) ⟶ Hⁿ⁺¹(F(I₁))` of the homology sequence of the short exact
sequence of complexes `F(I₁) ⟶ F(I₂) ⟶ F(I₃)`, transported along the isomorphisms
`RⁿF(S.X₃) ≅ Hⁿ(F(I₃))` and `Rⁿ⁺¹F(S.X₁) ≅ Hⁿ⁺¹(F(I₁))`. In particular the connecting morphism
does not depend on the resolutions (Tôhoku §2.3, pp. 24–25). -/
theorem rightDerivedδ_eq_of_injectiveResolutionSequence (hS : S.ShortExact)
    (E : InjectiveResolutionSequence S) (n : ℕ) :
    rightDerivedδ F hS n =
      (E.I₃.isoRightDerivedObj F n).hom ≫ (E.shortExact_map F).δ n (n + 1) rfl ≫
        (E.I₁.isoRightDerivedObj F (n + 1)).inv :=
  (rightDerivedδ_eq_δOfResolution F hS E.resolution E.shortExact_resolution_cocomplex_X n).trans
    (E.δOfResolution_resolution F n)

end ProjectEpisteme
