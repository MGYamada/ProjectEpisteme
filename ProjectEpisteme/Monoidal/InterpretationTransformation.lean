/-
Copyright (c) 2026 Masahiko G. Yamada. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import ProjectEpisteme.Monoidal.InterpretationNaturality

/-!
# Monoidal natural transformations between interpretations of colored braids

Library layer of the Monoidal track, phase 2D of the design and Phase 3 of the Joyal–Street
roadmap (`docs/Project_Episteme_Joyal_Street_Coherence_Roadmap.md`, §2.3).

Source: A. Joyal and R. Street, "Braided monoidal categories", Macquarie Mathematics Report
860081 (1986), §4, proof of Theorem 4, pp. 18–19. For braided strong monoidal functors `φ` and
`ψ` out of the braid category and an arrow `f : φ(1) → ψ(1)`, the source defines `α_n` by the
square `α_n ∘ φ̃ⁿ = ψ̃ⁿ ∘ fⁿ` and says that one is forced to, in order to have a monoidal natural
transformation `α` with `α_1 = f`. It says that the naturality of `α` follows from the
naturality of `φ̃`, `ψ̃` and the braidedness of `φ`, `ψ`. Ledger: `docs/ledger/js/JS86.md`, row
JS86-S4-04.

This file has the two halves of that argument, for a type `A` of colors and a braided monoidal
category `C`.

* A family of morphisms `f a : F a ⟶ F' a` defines a monoidal natural transformation
  `ColoredBraid.interpNatTrans f : interp F ⟶ interp F'`, and this is compatible with
  identities and composition. Its component at a word is the source's `fⁿ`.
* The isomorphism `isoInterp G : G ≅ interp (G.obj ∘ of)` of the previous module is natural in
  the braided functor `G`, for monoidal natural transformations
  (`ColoredBraid.isoInterp_hom_naturality`). This is the source's square. A monoidal natural
  transformation between monoidal functors out of the colored braid category is determined by
  its components at the one-letter words (`ColoredBraid.natTrans_ext_of_app_of`): this is
  "we are forced to".

## Construction

* `tensorListHom f l` is the tensor product of the `f a` along the letters of a list. It is
  compatible with the comparison `appendIso` of a concatenation
  (`tensorListHom_tensor_comp_appendIso_hom`).
* The steps of a braid for `F` and for `F'` end at lists that are equal, but the equality is not
  definitional. `Step.Natural f s s'` says that two steps end at the same list and form a
  commutative square with `tensorListHom f`. It holds for the braiding steps and their inverses
  (`swapStep_natural`, `swapStep'_natural`, from the naturality of the braiding), it passes to
  products of families of steps (`StepFamily.Natural.mul`), and so it holds for the steps of
  every braid (`braidSteps_natural`), by induction along words in the generators and their
  inverses.
* `app_comp_mapTensorListIso_hom`: for a monoidal natural transformation `α : G ⟶ G'` between
  monoidal functors, the comparison `mapTensorListIso` is natural. This uses the two axioms of a
  monoidal natural transformation and no braiding.

## Main declarations

* `BraidInterpretation.tensorListHom`, `BraidInterpretation.Step.Natural`,
  `BraidInterpretation.braidSteps_natural`.
* `BraidInterpretation.app_comp_mapTensorListIso_hom`.
* `ColoredBraid.interpNatTrans`, `ColoredBraid.interpNatTrans_isMonoidal`,
  `ColoredBraid.interpNatTrans_id`, `ColoredBraid.interpNatTrans_comp`.
* `ColoredBraid.app_word`, `ColoredBraid.natTrans_ext_of_app_of`,
  `ColoredBraid.isoInterp_hom_naturality`.

## Hypotheses

`tensorListHom`, `Step.Natural`, `app_comp_mapTensorListIso_hom`, `app_word` and
`natTrans_ext_of_app_of` need monoidal categories and monoidal functors. The braiding is needed
for the steps of a braid, and so for `interpNatTrans` and `isoInterp_hom_naturality`.

## Size, choice and computability

As in `Interpretation.lean`. No definition is marked `noncomputable`.
-/

@[expose] public section

namespace ProjectEpisteme

open CategoryTheory MonoidalCategory BraidedCategory
open Functor.LaxMonoidal Functor.OplaxMonoidal

universe v₁ v₂ u₁ u₂ u

namespace BraidInterpretation

/-! ## The tensor product of a family of morphisms along a list -/

section Monoidal

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C] {A : Type u}
  {F F' F'' : A → C}

/-- The tensor product of the morphisms `f a : F a ⟶ F' a` along the letters of a list, between
the tensor products of the list for `F` and for `F'`. -/
def tensorListHom (f : ∀ a, F a ⟶ F' a) : (l : List A) → (tensorList F l ⟶ tensorList F' l)
  | [] => 𝟙 (𝟙_ C)
  | a :: l => f a ⊗ₘ tensorListHom f l

@[simp]
theorem tensorListHom_nil (f : ∀ a, F a ⟶ F' a) : tensorListHom f [] = 𝟙 (𝟙_ C) :=
  rfl

@[simp]
theorem tensorListHom_cons (f : ∀ a, F a ⟶ F' a) (a : A) (l : List A) :
    tensorListHom f (a :: l) = f a ⊗ₘ tensorListHom f l :=
  rfl

@[simp]
theorem tensorListHom_id : ∀ l : List A,
    tensorListHom (fun a ↦ 𝟙 (F a)) l = 𝟙 (tensorList F l)
  | [] => rfl
  | a :: l => by
    rw [tensorListHom_cons, tensorListHom_id l]
    exact id_tensorHom_id _ _

@[reassoc (attr := simp)]
theorem tensorListHom_comp (f : ∀ a, F a ⟶ F' a) (g : ∀ a, F' a ⟶ F'' a) : ∀ l : List A,
    tensorListHom f l ≫ tensorListHom g l = tensorListHom (fun a ↦ f a ≫ g a) l
  | [] => Category.id_comp _
  | a :: l => by
    rw [tensorListHom_cons, tensorListHom_cons, tensorHom_comp_tensorHom,
      tensorListHom_comp f g l]
    rfl

/-- The tensor product of a family of morphisms is compatible with an equality of lists. -/
@[reassoc]
theorem tensorListHom_comp_eqToHom (f : ∀ a, F a ⟶ F' a) {l₁ l₂ : List A} (e : l₁ = l₂) :
    tensorListHom f l₁ ≫ eqToHom (congrArg (tensorList F') e) =
      eqToHom (congrArg (tensorList F) e) ≫ tensorListHom f l₂ := by
  subst e
  simp

/-- The comparison of a concatenation is natural in the family of objects. -/
@[reassoc]
theorem tensorListHom_tensor_comp_appendIso_hom (f : ∀ a, F a ⟶ F' a) : ∀ l l' : List A,
    (tensorListHom f l ⊗ₘ tensorListHom f l') ≫ (appendIso F' l l').hom =
      (appendIso F l l').hom ≫ tensorListHom f (l ++ l')
  | [], l' => by
    rw [appendIso_nil_hom, appendIso_nil_hom, tensorListHom_nil, id_tensorHom]
    exact leftUnitor_naturality _
  | a :: l, l' => by
    have ih := tensorListHom_tensor_comp_appendIso_hom f l l'
    change ((f a ⊗ₘ tensorListHom f l) ⊗ₘ tensorListHom f l') ≫
        (α_ (F' a) (tensorList F' l) (tensorList F' l')).hom ≫ F' a ◁ (appendIso F' l l').hom =
      ((α_ (F a) (tensorList F l) (tensorList F l')).hom ≫ F a ◁ (appendIso F l l').hom) ≫
        (f a ⊗ₘ tensorListHom f (l ++ l'))
    rw [associator_naturality_assoc, Category.assoc, ← id_tensorHom, ← id_tensorHom,
      tensorHom_comp_tensorHom, tensorHom_comp_tensorHom, Category.comp_id, Category.id_comp,
      ih]

/-! ## Steps that are compatible with a family of morphisms -/

/-- A step for `F` and a step for `F'` out of the same list are compatible with a family of
morphisms `f a : F a ⟶ F' a` when they end at the same list and form a commutative square with
the tensor products of the `f a`. -/
structure Step.Natural (f : ∀ a, F a ⟶ F' a) {l : List A} (s : Step F l) (s' : Step F' l) :
    Prop where
  /-- The two steps end at the same list. -/
  target_eq : s.target = s'.target
  /-- The square of the two steps and the tensor products of the family commutes. -/
  comm : s.hom ≫ tensorListHom f s.target ≫ eqToHom (congrArg (tensorList F') target_eq) =
    tensorListHom f l ≫ s'.hom

namespace Step.Natural

variable {f : ∀ a, F a ⟶ F' a}

variable (f) in
protected theorem id (l : List A) : Step.Natural f (Step.id F l) (Step.id F' l) :=
  ⟨rfl, by simp⟩

theorem cons (a : A) {l : List A} {s : Step F l} {s' : Step F' l} (h : Step.Natural f s s') :
    Step.Natural f (s.cons a) (s'.cons a) := by
  obtain ⟨t, hl, sh⟩ := s
  obtain ⟨t', hl', sh'⟩ := s'
  obtain ⟨e, c⟩ := h
  dsimp only at e
  subst e
  rw [eqToHom_refl, Category.comp_id] at c
  refine ⟨rfl, ?_⟩
  change F a ◁ sh ≫ (f a ⊗ₘ tensorListHom f t) ≫ 𝟙 _ = (f a ⊗ₘ tensorListHom f l) ≫ F' a ◁ sh'
  rw [Category.comp_id, ← id_tensorHom, ← id_tensorHom, tensorHom_comp_tensorHom,
    tensorHom_comp_tensorHom, Category.id_comp, Category.comp_id, c]

/-- A step followed by the step of a family: compatibility passes to the composite. -/
theorem comp_step {n : ℕ} {l : List A} {s : Step F l} {s' : Step F' l}
    (hs : Step.Natural f s s') {ψ : StepFamily F n} {ψ' : StepFamily F' n}
    (hψ : ∀ (m : List A) (hm : m.length = n), Step.Natural f (ψ.step m hm) (ψ'.step m hm))
    (h : s.target.length = n) (h' : s'.target.length = n) :
    Step.Natural f (s.comp (ψ.step s.target h)) (s'.comp (ψ'.step s'.target h')) := by
  obtain ⟨t, hl, sh⟩ := s
  obtain ⟨t', hl', sh'⟩ := s'
  obtain ⟨e, c⟩ := hs
  dsimp only at e
  subst e
  rw [eqToHom_refl, Category.comp_id] at c
  obtain ⟨e₂, c₂⟩ := hψ t h
  refine ⟨e₂, ?_⟩
  change (sh ≫ (ψ.step t h).hom) ≫ tensorListHom f (ψ.step t h).target ≫ eqToHom _ =
    tensorListHom f l ≫ sh' ≫ (ψ'.step t h).hom
  rw [Category.assoc, c₂, reassoc_of% c]

/-- The morphisms of two compatible steps, to the tensor products of a list that is equal to
their targets, form a commutative square with the tensor products of the family. -/
theorem toHom_comp {l l' : List A} {s : Step F l} {s' : Step F' l} (hs : Step.Natural f s s')
    (h : s.target = l') (h' : s'.target = l') :
    s.toHom h ≫ tensorListHom f l' = tensorListHom f l ≫ s'.toHom h' := by
  obtain ⟨t, hl, sh⟩ := s
  obtain ⟨t', hl', sh'⟩ := s'
  obtain ⟨e, c⟩ := hs
  dsimp only at e h h'
  subst h
  subst h'
  simpa [Step.toHom] using c

end Step.Natural

/-- Two families of steps, for `F` and for `F'`, are compatible with a family of morphisms when
their steps out of every list are. -/
def StepFamily.Natural (f : ∀ a, F a ⟶ F' a) {n : ℕ} (φ : StepFamily F n)
    (φ' : StepFamily F' n) : Prop :=
  ∀ (l : List A) (h : l.length = n), Step.Natural f (φ.step l h) (φ'.step l h)

theorem StepFamily.Natural.one (f : ∀ a, F a ⟶ F' a) (n : ℕ) :
    StepFamily.Natural f (1 : StepFamily F n) (1 : StepFamily F' n) :=
  fun l _ ↦ Step.Natural.id f l

theorem StepFamily.Natural.mul {f : ∀ a, F a ⟶ F' a} {n : ℕ} {φ ψ : StepFamily F n}
    {φ' ψ' : StepFamily F' n} (hφ : StepFamily.Natural f φ φ')
    (hψ : StepFamily.Natural f ψ ψ') : StepFamily.Natural f (φ * ψ) (φ' * ψ') :=
  fun l h ↦ (hφ l h).comp_step hψ _ _

end Monoidal

/-! ## The braiding steps are natural in the family of objects -/

section Braided

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C] [BraidedCategory C] {A : Type u}
  {F F' : A → C}

/-- `swapHom` is natural in its three factors. -/
@[reassoc]
theorem swapHom_naturality₃ {X X' Y Y' W W' : C} (f : X ⟶ X') (g : Y ⟶ Y') (h : W ⟶ W') :
    swapHom X Y W ≫ (g ⊗ₘ (f ⊗ₘ h)) = (f ⊗ₘ (g ⊗ₘ h)) ≫ swapHom X' Y' W' := by
  simp only [swapHom, Category.assoc]
  rw [← associator_naturality, associator_inv_naturality_assoc, ← tensorHom_id, ← tensorHom_id,
    tensorHom_comp_tensorHom_assoc, tensorHom_comp_tensorHom_assoc, braiding_naturality,
    Category.id_comp, Category.comp_id]

/-- `swapInv` is natural in its three factors. -/
@[reassoc]
theorem swapInv_naturality₃ {X X' Y Y' W W' : C} (f : X ⟶ X') (g : Y ⟶ Y') (h : W ⟶ W') :
    swapInv X Y W ≫ (g ⊗ₘ (f ⊗ₘ h)) = (f ⊗ₘ (g ⊗ₘ h)) ≫ swapInv X' Y' W' := by
  simp only [swapInv, Category.assoc]
  rw [← associator_naturality, associator_inv_naturality_assoc, ← tensorHom_id, ← tensorHom_id,
    tensorHom_comp_tensorHom_assoc, tensorHom_comp_tensorHom_assoc, braiding_inv_naturality,
    Category.id_comp, Category.comp_id]

/-- The braiding steps at position `i` for `F` and for `F'` are compatible with a family of
morphisms. -/
theorem swapStep_natural (f : ∀ a, F a ⟶ F' a) : ∀ (i : ℕ) (l : List A),
    Step.Natural f (swapStep F i l) (swapStep F' i l)
  | 0, [] => Step.Natural.id f []
  | 0, [a] => Step.Natural.id f [a]
  | 0, a :: b :: l => ⟨rfl, by
      change swapHom (F a) (F b) (tensorList F l) ≫
          (f b ⊗ₘ (f a ⊗ₘ tensorListHom f l)) ≫ 𝟙 _ =
        (f a ⊗ₘ (f b ⊗ₘ tensorListHom f l)) ≫ swapHom (F' a) (F' b) (tensorList F' l)
      rw [Category.comp_id, swapHom_naturality₃]⟩
  | _ + 1, [] => Step.Natural.id f []
  | i + 1, a :: l => (swapStep_natural f i l).cons a

/-- The inverse braiding steps at position `i` for `F` and for `F'` are compatible with a family
of morphisms. -/
theorem swapStep'_natural (f : ∀ a, F a ⟶ F' a) : ∀ (i : ℕ) (l : List A),
    Step.Natural f (swapStep' F i l) (swapStep' F' i l)
  | 0, [] => Step.Natural.id f []
  | 0, [a] => Step.Natural.id f [a]
  | 0, a :: b :: l => ⟨rfl, by
      change swapInv (F a) (F b) (tensorList F l) ≫
          (f b ⊗ₘ (f a ⊗ₘ tensorListHom f l)) ≫ 𝟙 _ =
        (f a ⊗ₘ (f b ⊗ₘ tensorListHom f l)) ≫ swapInv (F' a) (F' b) (tensorList F' l)
      rw [Category.comp_id, swapInv_naturality₃]⟩
  | _ + 1, [] => Step.Natural.id f []
  | i + 1, a :: l => (swapStep'_natural f i l).cons a

/-- The steps of a braid for `F` and for `F'` are compatible with a family of morphisms. -/
theorem braidSteps_natural (f : ∀ a, F a ⟶ F' a) {n : ℕ} (b : BraidGroup n) :
    StepFamily.Natural f (braidSteps F n b) (braidSteps F' n b) := by
  induction b using BraidGroup.induction_on' with
  | one =>
    rw [map_one, map_one]
    exact StepFamily.Natural.one f n
  | mul_σ a i ih =>
    rw [map_mul, map_mul, braidSteps_σ, braidSteps_σ]
    exact ih.mul fun l _ ↦ swapStep_natural f i.val l
  | mul_σ_inv a i ih =>
    rw [map_mul, map_mul, braidSteps_σ_inv, braidSteps_σ_inv]
    exact ih.mul fun l _ ↦ swapStep'_natural f i.val l

end Braided

/-! ## Monoidal natural transformations and the tensor product of a list -/

section MonoidalFunctor

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C]
  {D : Type u₂} [Category.{v₂} D] [MonoidalCategory D]
  {G G' : C ⥤ D} [G.Monoidal] [G'.Monoidal] (α : G ⟶ G') [NatTrans.IsMonoidal α]
  {A : Type u} (F : A → C)

/-- A monoidal natural transformation is compatible with the inverses of the tensorators. -/
@[reassoc]
theorem app_tensor_comp_δ (X Y : C) :
    α.app (X ⊗ Y) ≫ δ G' X Y = δ G X Y ≫ (α.app X ⊗ₘ α.app Y) := by
  rw [← cancel_epi (μ G X Y), NatTrans.IsMonoidal.tensor_assoc, Functor.Monoidal.μ_δ,
    Category.comp_id, Functor.Monoidal.μ_δ_assoc]

/-- A monoidal natural transformation is compatible with the inverses of the units. -/
@[reassoc]
theorem app_unit_comp_η : α.app (𝟙_ C) ≫ η G' = η G := by
  rw [← cancel_epi (ε G), NatTrans.IsMonoidal.unit_assoc, Functor.Monoidal.ε_η,
    Functor.Monoidal.ε_η]

/-- The comparison of the image of the tensor product of a list with the tensor product of the
images of its letters is natural in the monoidal functor. -/
@[reassoc]
theorem app_comp_mapTensorListIso_hom : ∀ l : List A,
    α.app (tensorList F l) ≫ (mapTensorListIso G' F l).hom =
      (mapTensorListIso G F l).hom ≫
        tensorListHom (F := G.obj ∘ F) (F' := G'.obj ∘ F) (fun a ↦ α.app (F a)) l
  | [] => by
    rw [mapTensorListIso_nil_hom, mapTensorListIso_nil_hom, tensorListHom_nil,
      Category.comp_id]
    exact app_unit_comp_η α
  | a :: l => by
    have ih := app_comp_mapTensorListIso_hom l
    rw [mapTensorListIso_cons_hom, mapTensorListIso_cons_hom, tensorListHom_cons]
    change α.app (F a ⊗ tensorList F l) ≫ δ G' (F a) (tensorList F l) ≫
        G'.obj (F a) ◁ (mapTensorListIso G' F l).hom =
      (δ G (F a) (tensorList F l) ≫ G.obj (F a) ◁ (mapTensorListIso G F l).hom) ≫
        (α.app (F a) ⊗ₘ
          tensorListHom (F := G.obj ∘ F) (F' := G'.obj ∘ F) (fun a ↦ α.app (F a)) l)
    rw [app_tensor_comp_δ_assoc, Category.assoc, ← id_tensorHom, ← id_tensorHom,
      tensorHom_comp_tensorHom, tensorHom_comp_tensorHom, Category.comp_id, Category.id_comp,
      ih]

end MonoidalFunctor

end BraidInterpretation

namespace ColoredBraid

open BraidInterpretation

/-! ## The interpretation is a functor of the family of objects -/

section Functorial

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C] [BraidedCategory C] {A : Type u}
  {F F' F'' : A → C}

/-- The interpretations of a morphism for `F` and for `F'` form a commutative square with the
tensor products of a family of morphisms. -/
@[reassoc]
theorem interpMap_comp_tensorListHom (f : ∀ a, F a ⟶ F' a) {X Y : ColoredBraid A}
    (g : X ⟶ Y) :
    interpMap F g ≫ tensorListHom f Y.toList = tensorListHom f X.toList ≫ interpMap F' g :=
  (braidSteps_natural f g.braid X.toList X.length_toList).toHom_comp _ _

/-- The natural transformation between two interpretations that a family of morphisms
`f a : F a ⟶ F' a` defines: its component at a word is the tensor product of the `f a` along
the letters of the word. -/
def interpNatTrans (f : ∀ a, F a ⟶ F' a) : interp F ⟶ interp F' where
  app X := tensorListHom f X.toList
  naturality _ _ g := interpMap_comp_tensorListHom f g

@[simp]
theorem interpNatTrans_app (f : ∀ a, F a ⟶ F' a) (X : ColoredBraid A) :
    (interpNatTrans f).app X = tensorListHom f X.toList :=
  rfl

/-- The natural transformation that a family of morphisms defines is monoidal. -/
instance interpNatTrans_isMonoidal (f : ∀ a, F a ⟶ F' a) :
    NatTrans.IsMonoidal (interpNatTrans f) where
  unit := by
    change eqToHom (congrArg (tensorList F) (toList_tensorUnit (A := A)).symm) ≫
        tensorListHom f (𝟙_ (ColoredBraid A)).toList =
      eqToHom (congrArg (tensorList F') (toList_tensorUnit (A := A)).symm)
    rw [← tensorListHom_comp_eqToHom f (toList_tensorUnit (A := A)).symm, tensorListHom_nil,
      Category.id_comp]
  tensor X Y := by
    change ((appendIso F X.toList Y.toList).hom ≫
        eqToHom (congrArg (tensorList F) (toList_tensorObj X Y).symm)) ≫
          tensorListHom f (X ⊗ Y).toList =
      (tensorListHom f X.toList ⊗ₘ tensorListHom f Y.toList) ≫
        (appendIso F' X.toList Y.toList).hom ≫
          eqToHom (congrArg (tensorList F') (toList_tensorObj X Y).symm)
    rw [Category.assoc, ← tensorListHom_comp_eqToHom f (toList_tensorObj X Y).symm,
      tensorListHom_tensor_comp_appendIso_hom_assoc]

theorem interpNatTrans_id : interpNatTrans (fun a ↦ 𝟙 (F a)) = 𝟙 (interp F) := by
  ext X
  exact tensorListHom_id X.toList

theorem interpNatTrans_comp (f : ∀ a, F a ⟶ F' a) (g : ∀ a, F' a ⟶ F'' a) :
    interpNatTrans (fun a ↦ f a ≫ g a) = interpNatTrans f ≫ interpNatTrans g := by
  ext X
  exact (tensorListHom_comp f g X.toList).symm

end Functorial

/-! ## Monoidal natural transformations out of the colored braid category -/

section Determined

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C] {A : Type u}
  {G G' : ColoredBraid A ⥤ C} [G.Monoidal] [G'.Monoidal]

/-- The component of a monoidal natural transformation at the tensor product of the letters of a
list is the tensor product of its components at the letters, between the comparisons of the two
functors. -/
theorem app_word (α : G ⟶ G') [NatTrans.IsMonoidal α] (l : List A) :
    α.app (word l) = (mapTensorListIso G of l).hom ≫
      tensorListHom (F := G.obj ∘ of) (F' := G'.obj ∘ of) (fun a ↦ α.app (of a)) l ≫
        (mapTensorListIso G' of l).inv := by
  rw [← app_comp_mapTensorListIso_hom_assoc, Iso.hom_inv_id, Category.comp_id]

/-- Monoidal natural transformations between monoidal functors out of the colored braid category
are equal when their components at the one-letter words are equal. -/
theorem natTrans_ext_of_app_of {α β : G ⟶ G'} [NatTrans.IsMonoidal α] [NatTrans.IsMonoidal β]
    (h : ∀ a : A, α.app (of a) = β.app (of a)) : α = β := by
  ext X
  obtain ⟨l, rfl⟩ : ∃ l : List A, X = word l := ⟨X.toList, (word_toList X).symm⟩
  rw [app_word α, app_word β]
  simp only [h]

end Determined

/-! ## The comparison with the interpretation is natural in the braided functor -/

section Natural

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C] [BraidedCategory C] {A : Type u}
  {G G' : ColoredBraid A ⥤ C} [G.Braided] [G'.Braided]

/-- The isomorphism of a braided functor with the interpretation of its values on the one-letter
words is natural for monoidal natural transformations. -/
@[reassoc]
theorem isoInterp_hom_naturality (α : G ⟶ G') [NatTrans.IsMonoidal α] :
    α ≫ (isoInterp G').hom = (isoInterp G).hom ≫
      interpNatTrans (F := G.obj ∘ of) (F' := G'.obj ∘ of) (fun a ↦ α.app (of a)) := by
  ext X
  have key : α.app X ≫ G'.map (eqToHom (word_toList X).symm) ≫
        (mapTensorListIso G' of X.toList).hom =
      (G.map (eqToHom (word_toList X).symm) ≫ (mapTensorListIso G of X.toList).hom) ≫
        tensorListHom (F := G.obj ∘ of) (F' := G'.obj ∘ of) (fun a ↦ α.app (of a))
          X.toList := by
    rw [Category.assoc, ← app_comp_mapTensorListIso_hom α of X.toList, α.naturality_assoc]
  rw [NatTrans.comp_app, NatTrans.comp_app, isoInterp_hom_app, isoInterp_hom_app]
  exact key

end Natural

end ColoredBraid

/-! ## Axiom audit -/

/-- info: 'ProjectEpisteme.ColoredBraid.interpNatTrans' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms ColoredBraid.interpNatTrans

/-- info: 'ProjectEpisteme.ColoredBraid.interpNatTrans_isMonoidal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms ColoredBraid.interpNatTrans_isMonoidal

/-- info: 'ProjectEpisteme.ColoredBraid.natTrans_ext_of_app_of' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms ColoredBraid.natTrans_ext_of_app_of

/-- info: 'ProjectEpisteme.ColoredBraid.isoInterp_hom_naturality' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms ColoredBraid.isoInterp_hom_naturality

end ProjectEpisteme
