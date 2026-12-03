/-
Copyright (c) 2026 Masahiko G. Yamada. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import ProjectEpisteme.Monoidal.InterpretationSelf

/-!
# The interpretation of colored braids commutes with braided functors

Library layer of the Monoidal track, phase 2D of the design and Phase 3 of the Joyal–Street
roadmap (`docs/Project_Episteme_Joyal_Street_Coherence_Roadmap.md`, §2.3).

Source: A. Joyal and R. Street, "Braided monoidal categories", Macquarie Mathematics Report
860081 (1986), §4, proof of Theorem 4, pp. 18–19, the part that shows that evaluation at `1` is
fully faithful. For a braided strong monoidal functor `φ` out of the braid category the source
defines `φ̃ⁿ : φ(1)ⁿ → φ(n)` by induction on `n`, from the unit and the tensorator of `φ`. It
says that the naturality of the transformation built from `φ̃` follows from the braidedness of
`φ`, since it suffices to check it on the generators `τ_i`, and that its monoidality follows
from the commutativity of the square that compares `φ̃ᵐ ⊗ φ̃ⁿ` with `φ̃ᵐ⁺ⁿ`, which can be proved by
induction directly. Ledger: `docs/ledger/js/JS86.md`, row JS86-S4-04, which stays unreviewed.

For braided monoidal categories `C` and `D`, a braided functor `G : C ⥤ D` and a family
`F : A → C`, this file gives a monoidal natural isomorphism `interp F ⋙ G ≅ interp (G.obj ∘ F)`
(`ColoredBraid.interpCompIso`). With `ColoredBraid.interpOfIso` it follows that a braided
functor out of the colored braid category is the interpretation of its values on the letters,
up to a monoidal natural isomorphism (`ColoredBraid.isoInterp`).

## Construction

* `mapTensorListIso G F l : G.obj (tensorList F l) ≅ tensorList (G.obj ∘ F) l` is built from the
  unit and the tensorator of a monoidal functor `G`, by recursion on the list. For `F = of` its
  inverse is the source's `φ̃ⁿ`. The source adds a letter on the right at each step, and
  `tensorList` nests to the right, so the recursion here adds it on the left.
* `μ_comp_map_appendIso_hom` is the source's square, for two lists and the comparison
  `appendIso` of their concatenation. It is proved by induction on the first list, with
  mathlib's `monoidal` tactic for the rebracketing. This part uses no braiding.
* `map_swapHom`: a braided functor carries the exchange of the first two factors of
  `X ⊗ (Y ⊗ W)` to the exchange of the first two factors of the images. `swapStep_map` extends
  this to the braiding step at each position of a list.
* `StepFamily.mapHom` is a homomorphism of monoids, and the two homomorphisms
  `braidSteps (G.obj ∘ F) n` and `(StepFamily.mapHom G F n).comp (braidSteps F n)` out of the
  braid group agree on the generators, so they are equal (`BraidGroup.monoidHom_ext`,
  `mapHom_comp_braidSteps`). This is the check on the `τ_i`.

## Main declarations

* `BraidInterpretation.mapTensorListIso`, `BraidInterpretation.μ_comp_map_appendIso_hom`.
* `BraidInterpretation.map_swapHom`, `BraidInterpretation.swapStep_map`,
  `BraidInterpretation.mapHom_comp_braidSteps`.
* `ColoredBraid.interpMap_comp`, `ColoredBraid.interpCompIso`,
  `ColoredBraid.interpCompIso_isMonoidal`.
* `ColoredBraid.isoInterp`, `ColoredBraid.isoInterp_isMonoidal`.

## Hypotheses

The declarations of the first two sections need a monoidal functor between monoidal
categories. The rest need braided categories and a braided functor, which in mathlib is a
strong monoidal functor that commutes with the braidings (`CategoryTheory.Functor.Braided`).

## Size, choice and computability

As in `Interpretation.lean`. No definition is marked `noncomputable`.
-/

@[expose] public section

namespace ProjectEpisteme

open CategoryTheory MonoidalCategory BraidedCategory
open Functor.LaxMonoidal Functor.OplaxMonoidal

universe v₁ v₂ u₁ u₂ u

namespace BraidInterpretation

section Monoidal

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C]
  {D : Type u₂} [Category.{v₂} D] [MonoidalCategory D]
  (G : C ⥤ D) [G.Monoidal] {A : Type u} (F : A → C)

/-! ## The image of the tensor product of a list -/

/-- The comparison of the image of the tensor product of a list with the tensor product of the
images of its letters, built from the unit and the tensorator of the functor. -/
def mapTensorListIso :
    (l : List A) → (G.obj (tensorList F l) ≅ tensorList (G.obj ∘ F) l)
  | [] => (Functor.Monoidal.εIso G).symm
  | a :: l => (Functor.Monoidal.μIso G (F a) (tensorList F l)).symm ≪≫
      whiskerLeftIso (G.obj (F a)) (mapTensorListIso l)

@[simp]
theorem mapTensorListIso_nil_hom : (mapTensorListIso G F []).hom = η G :=
  rfl

@[simp]
theorem mapTensorListIso_nil_inv : (mapTensorListIso G F []).inv = ε G :=
  rfl

@[simp]
theorem mapTensorListIso_cons_hom (a : A) (l : List A) :
    (mapTensorListIso G F (a :: l)).hom =
      δ G (F a) (tensorList F l) ≫ G.obj (F a) ◁ (mapTensorListIso G F l).hom :=
  rfl

@[simp]
theorem mapTensorListIso_cons_inv (a : A) (l : List A) :
    (mapTensorListIso G F (a :: l)).inv =
      G.obj (F a) ◁ (mapTensorListIso G F l).inv ≫ μ G (F a) (tensorList F l) :=
  rfl

/-- The comparison is compatible with an equality of lists. -/
@[reassoc]
theorem map_eqToHom_comp_mapTensorListIso_hom {l₁ l₂ : List A} (e : l₁ = l₂) :
    G.map (eqToHom (congrArg (tensorList F) e)) ≫ (mapTensorListIso G F l₂).hom =
      (mapTensorListIso G F l₁).hom ≫ eqToHom (congrArg (tensorList (G.obj ∘ F)) e) := by
  subst e
  simp

/-- The comparison is compatible with the comparison of a concatenation: this is the coherence
of the tensorator of the functor along a list. -/
@[reassoc]
theorem μ_comp_map_appendIso_hom : ∀ l l' : List A,
    μ G (tensorList F l) (tensorList F l') ≫ G.map (appendIso F l l').hom ≫
        (mapTensorListIso G F (l ++ l')).hom =
      ((mapTensorListIso G F l).hom ⊗ₘ (mapTensorListIso G F l').hom) ≫
        (appendIso (G.obj ∘ F) l l').hom
  | [], l' => by
    simp only [appendIso_nil_hom, mapTensorListIso_nil_hom, List.nil_append,
      Functor.Monoidal.map_leftUnitor, Category.assoc, Functor.Monoidal.μ_δ_assoc,
      tensorHom_def]
    monoidal
  | a :: l, l' => by
    have ih := μ_comp_map_appendIso_hom l l'
    simp only [appendIso_cons_hom, mapTensorListIso_cons_hom, List.cons_append,
      Functor.map_comp, Functor.Monoidal.map_associator, Functor.Monoidal.map_whiskerLeft,
      Category.assoc, Functor.Monoidal.μ_δ_assoc]
    calc _ = δ G (F a) (tensorList F l) ▷ G.obj (tensorList F l') ≫ (α_ _ _ _).hom ≫
          G.obj (F a) ◁ (μ G (tensorList F l) (tensorList F l') ≫
            G.map (appendIso F l l').hom ≫ (mapTensorListIso G F (l ++ l')).hom) := by
          simp only [MonoidalCategory.whiskerLeft_comp]
      _ = δ G (F a) (tensorList F l) ▷ G.obj (tensorList F l') ≫ (α_ _ _ _).hom ≫
          G.obj (F a) ◁ (((mapTensorListIso G F l).hom ⊗ₘ (mapTensorListIso G F l').hom) ≫
            (appendIso (G.obj ∘ F) l l').hom) := by rw [ih]
      _ = _ := by
          simp only [tensorHom_def, Function.comp_apply]
          monoidal

/-! ## The image of a step -/

namespace Step

variable {F}

/-- The image of a step under a monoidal functor, between the tensor products of the images of
the letters. -/
abbrev map {l : List A} (s : Step F l) : Step (G.obj ∘ F) l :=
  ⟨s.target, s.length_eq,
    (mapTensorListIso G F l).inv ≫ G.map s.hom ≫ (mapTensorListIso G F s.target).hom⟩

variable (F) in
theorem map_id (l : List A) : (Step.id F l).map G = Step.id (G.obj ∘ F) l :=
  ext_heq rfl (heq_of_eq
    (show (mapTensorListIso G F l).inv ≫ G.map (𝟙 _) ≫ (mapTensorListIso G F l).hom = 𝟙 _ by
      simp))

theorem map_comp {l : List A} (s : Step F l) (t : Step F s.target) :
    (s.comp t).map G = (s.map G).comp (t.map G) :=
  ext_heq rfl (heq_of_eq
    (show (mapTensorListIso G F l).inv ≫ G.map (s.hom ≫ t.hom) ≫
        (mapTensorListIso G F t.target).hom =
      ((mapTensorListIso G F l).inv ≫ G.map s.hom ≫ (mapTensorListIso G F s.target).hom) ≫
        (mapTensorListIso G F s.target).inv ≫ G.map t.hom ≫
          (mapTensorListIso G F t.target).hom by simp))

theorem map_cons (a : A) {l : List A} (s : Step F l) :
    (s.cons a).map G = (s.map G).cons a :=
  ext_heq rfl (heq_of_eq
    (show (mapTensorListIso G F (a :: l)).inv ≫ G.map (F a ◁ s.hom) ≫
        (mapTensorListIso G F (a :: s.target)).hom =
      G.obj (F a) ◁ ((mapTensorListIso G F l).inv ≫ G.map s.hom ≫
        (mapTensorListIso G F s.target).hom) by
      simp only [mapTensorListIso_cons_hom, mapTensorListIso_cons_inv,
        Functor.Monoidal.map_whiskerLeft, Category.assoc, Functor.Monoidal.μ_δ_assoc,
        MonoidalCategory.whiskerLeft_comp]))

theorem map_toHom {l l' : List A} (s : Step F l) (h : s.target = l') :
    (s.map G).toHom h =
      (mapTensorListIso G F l).inv ≫ G.map (s.toHom h) ≫ (mapTensorListIso G F l').hom := by
  subst h
  simp [toHom]

end Step

/-- The image of a family of steps, as a homomorphism of monoids. -/
def StepFamily.mapHom (n : ℕ) : StepFamily F n →* StepFamily (G.obj ∘ F) n where
  toFun φ := ⟨fun l h ↦ (φ.step l h).map G⟩
  map_one' := StepFamily.ext (by
    funext l h
    exact Step.map_id G F l)
  map_mul' φ ψ := StepFamily.ext (by
    funext l h
    exact Step.map_comp G _ _)

end Monoidal

section Braided

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C] [BraidedCategory C]
  {D : Type u₂} [Category.{v₂} D] [MonoidalCategory D] [BraidedCategory D]
  (G : C ⥤ D) [G.Braided] {A : Type u} (F : A → C)

/-! ## Braided functors and the braiding steps -/

/-- A braided functor carries the exchange of the first two factors of `X ⊗ (Y ⊗ W)` to the
exchange of the first two factors of `G X ⊗ (G Y ⊗ G W)`. -/
@[reassoc]
theorem map_swapHom (X Y W : C) :
    G.map (swapHom X Y W) ≫ δ G Y (X ⊗ W) ≫ G.obj Y ◁ δ G X W =
      δ G X (Y ⊗ W) ≫ G.obj X ◁ δ G Y W ≫ swapHom (G.obj X) (G.obj Y) (G.obj W) := by
  simp only [swapHom, Functor.map_comp, Functor.Monoidal.map_associator,
    Functor.Monoidal.map_associator_inv, Functor.Monoidal.map_whiskerRight,
    Functor.map_braiding, Category.assoc, comp_whiskerRight, Functor.Monoidal.μ_δ_assoc,
    Functor.Monoidal.whiskerRight_μ_δ_assoc, Functor.Monoidal.whiskerLeft_μ_δ,
    Category.comp_id]

/-- A braided functor carries the braiding step at position `i` to the braiding step at
position `i`. -/
theorem swapStep_map : ∀ (i : ℕ) (l : List A),
    (swapStep F i l).map G = swapStep (G.obj ∘ F) i l
  | 0, [] => Step.map_id G F []
  | 0, [a] => Step.map_id G F [a]
  | 0, a :: b :: l => Step.ext_heq rfl (heq_of_eq
      (show (mapTensorListIso G F (a :: b :: l)).inv ≫
          G.map (swapHom (F a) (F b) (tensorList F l)) ≫
            (mapTensorListIso G F (b :: a :: l)).hom =
          swapHom (G.obj (F a)) (G.obj (F b)) (tensorList (G.obj ∘ F) l) by
        rw [Iso.inv_comp_eq]
        simp only [mapTensorListIso_cons_hom, MonoidalCategory.whiskerLeft_comp,
          Category.assoc]
        rw [map_swapHom_assoc, swapHom_naturality]))
  | _ + 1, [] => Step.map_id G F []
  | i + 1, a :: l => by
    change ((swapStep F i l).cons a).map G = (swapStep (G.obj ∘ F) i l).cons a
    rw [Step.map_cons, swapStep_map i l]

/-- The steps of a braid for the images of the letters are the images of its steps. -/
theorem mapHom_comp_braidSteps (n : ℕ) :
    (StepFamily.mapHom G F n).comp (braidSteps F n) = braidSteps (G.obj ∘ F) n :=
  BraidGroup.monoidHom_ext fun i ↦ by
    rw [MonoidHom.comp_apply, braidSteps_σ, braidSteps_σ]
    exact StepFamily.ext (by
      funext l h
      exact swapStep_map G F i.val l)

theorem braidSteps_map_step {n : ℕ} (b : BraidGroup n) (l : List A) (h : l.length = n) :
    (braidSteps (G.obj ∘ F) n b).step l h = ((braidSteps F n b).step l h).map G := by
  rw [← mapHom_comp_braidSteps]
  rfl

end Braided

end BraidInterpretation

/-! ## The interpretation commutes with braided functors -/

namespace ColoredBraid

open BraidInterpretation

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C] [BraidedCategory C]
  {D : Type u₂} [Category.{v₂} D] [MonoidalCategory D] [BraidedCategory D]
  (G : C ⥤ D) [G.Braided] {A : Type u} (F : A → C)

/-- The interpretation of a morphism for the images of the letters is the image of its
interpretation. -/
theorem interpMap_comp {X Y : ColoredBraid A} (f : X ⟶ Y) :
    interpMap (G.obj ∘ F) f =
      (mapTensorListIso G F X.toList).inv ≫ G.map (interpMap F f) ≫
        (mapTensorListIso G F Y.toList).hom := by
  rw [interpMap, Step.toHom_congr (braidSteps_map_step G F f.braid X.toList X.length_toList)]
  exact Step.map_toHom G _ _

/-- The interpretation followed by a braided functor is the interpretation for the images of
the letters. -/
def interpCompIso : interp F ⋙ G ≅ interp (G.obj ∘ F) :=
  NatIso.ofComponents (fun X ↦ mapTensorListIso G F X.toList) (fun {X Y} f ↦ by
    change G.map (interpMap F f) ≫ (mapTensorListIso G F Y.toList).hom =
      (mapTensorListIso G F X.toList).hom ≫ interpMap (G.obj ∘ F) f
    rw [interpMap_comp G F f, Iso.hom_inv_id_assoc])

@[simp]
theorem interpCompIso_hom_app (X : ColoredBraid A) :
    (interpCompIso G F).hom.app X = (mapTensorListIso G F X.toList).hom :=
  rfl

/-- The isomorphism between the interpretation followed by a braided functor and the
interpretation for the images of the letters is monoidal. -/
instance interpCompIso_isMonoidal : NatTrans.IsMonoidal (interpCompIso G F).hom where
  unit := by
    change (ε G ≫ G.map (eqToHom (congrArg (tensorList F) (toList_tensorUnit (A := A)).symm))) ≫
        (mapTensorListIso G F (𝟙_ (ColoredBraid A)).toList).hom =
      eqToHom (congrArg (tensorList (G.obj ∘ F)) (toList_tensorUnit (A := A)).symm)
    rw [Category.assoc,
      map_eqToHom_comp_mapTensorListIso_hom G F (toList_tensorUnit (A := A)).symm,
      mapTensorListIso_nil_hom, Functor.Monoidal.ε_η_assoc]
  tensor X Y := by
    change (μ G (tensorList F X.toList) (tensorList F Y.toList) ≫
        G.map ((appendIso F X.toList Y.toList).hom ≫
          eqToHom (congrArg (tensorList F) (toList_tensorObj X Y).symm))) ≫
          (mapTensorListIso G F (X ⊗ Y).toList).hom =
      ((mapTensorListIso G F X.toList).hom ⊗ₘ (mapTensorListIso G F Y.toList).hom) ≫
        (appendIso (G.obj ∘ F) X.toList Y.toList).hom ≫
          eqToHom (congrArg (tensorList (G.obj ∘ F)) (toList_tensorObj X Y).symm)
    rw [Functor.map_comp, Category.assoc, Category.assoc,
      map_eqToHom_comp_mapTensorListIso_hom G F (toList_tensorObj X Y).symm,
      μ_comp_map_appendIso_hom_assoc]

/-! ## Braided functors out of the colored braid category -/

section Unique

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C] [BraidedCategory C] {A : Type u}
  (G : ColoredBraid A ⥤ C) [G.Braided]

/-- A braided functor out of the colored braid category is isomorphic to the interpretation of
its values on the one-letter words. -/
def isoInterp : G ≅ interp (G.obj ∘ of) :=
  G.leftUnitor.symm ≪≫ Functor.isoWhiskerRight (interpOfIso (A := A)).symm G ≪≫
    interpCompIso G of

@[simp]
theorem isoInterp_hom_app (X : ColoredBraid A) :
    (isoInterp G).hom.app X =
      G.map (eqToHom (word_toList X).symm) ≫ (mapTensorListIso G of X.toList).hom := by
  change 𝟙 _ ≫ G.map (eqToIso (word_toList X)).inv ≫ (mapTensorListIso G of X.toList).hom = _
  rw [Category.id_comp, eqToIso.inv]

/-- The isomorphism of a braided functor out of the colored braid category with the
interpretation of its values on the one-letter words is monoidal. -/
instance isoInterp_isMonoidal : NatTrans.IsMonoidal (isoInterp G).hom :=
  inferInstanceAs (NatTrans.IsMonoidal
    (G.leftUnitor.inv ≫ Functor.whiskerRight (interpOfIso (A := A)).inv G ≫
      (interpCompIso G of).hom))

end Unique

end ColoredBraid

/-! ## Axiom audit -/

/-- info: 'ProjectEpisteme.ColoredBraid.interpCompIso' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms ColoredBraid.interpCompIso

/-- info: 'ProjectEpisteme.ColoredBraid.interpCompIso_isMonoidal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms ColoredBraid.interpCompIso_isMonoidal

/-- info: 'ProjectEpisteme.ColoredBraid.isoInterp_isMonoidal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms ColoredBraid.isoInterp_isMonoidal

end ProjectEpisteme
