/-
Copyright (c) 2026 Masahiko G. Yamada. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Tactic.CategoryTheory.Monoidal.Basic
public import ProjectEpisteme.Monoidal.ColoredBraid

/-!
# The interpretation of colored braids in a braided monoidal category

Library layer of the Monoidal track, phase 2D of the design and Phase 3 of the Joyal–Street
roadmap (`docs/Project_Episteme_Joyal_Street_Coherence_Roadmap.md`, §2.2 and §2.3).

Source: A. Joyal and R. Street, "Braided monoidal categories", Macquarie Mathematics Report
860081 (1986), §4, proof of Theorem 4, pp. 17–18. For an object `A` of a braided strict monoidal
category the source defines the functor from the braid category by `φ(τ_i) = 1 ⊗ c_{A,A} ⊗ 1`,
and says that relation BG1 follows from B7 of its Proposition 1 and BG2 from functoriality of
the tensor product. Ledger: `docs/ledger/js/JS86.md`, row JS86-S4-04, which stays unreviewed:
this file builds the functor, `InterpretationMonoidal.lean` gives it its strong monoidal
structure, `InterpretationBraided.lean` proves that it is braided, and the equivalence of
Theorem 4 is not done.

For a braided monoidal category `C` and a family `F : A → C`, this file defines the functor
`ColoredBraid.interp F : ColoredBraid A ⥤ C`.

## Construction

* A word goes to the tensor product of its letters, nested to the right and ending with the
  unit (`tensorList`). The category `C` need not be strict, and no strictification is used.
* `swapHom X Y W : X ⊗ (Y ⊗ W) ⟶ Y ⊗ (X ⊗ W)` is the braiding of the first two factors. It
  satisfies the Yang–Baxter equation (`swapHom_yang_baxter`, from mathlib's
  `BraidedCategory.yang_baxter`) and is natural in `W` (`swapHom_naturality`).
* A `Step F l` is a morphism from the tensor product of the list `l` to that of another list of
  the same length. `swapStep F i l` is the braiding at positions `i` and `i + 1`. The lists are
  built by recursion, so the tensor product of the exchanged list unfolds by definition and the
  relations between the steps need no transport: `swapStep_comp_swapStep'` (the inverse),
  `swapStep_comm` (BG2) and `swapStep_braid` (BG1).
* A braid changes the word, so its interpretation is not an element of one automorphism group.
  `StepFamily F n` is the monoid of choices of a step out of every list of length `n`, and
  `braidSteps F n : BraidGroup n →* StepFamily F n` comes from the universal property
  `BraidGroup.lift`, through the units of the monoid.
* `braidSteps_target_ofFn` computes the list at the end of the steps of a braid `b` on the list
  of `c : Fin n → A`: it is the list of `c ∘ toPerm b`. The steps of the braid of a morphism
  `X ⟶ Y` therefore end at the word `Y`, and `interpMap` is their composite.

## Main declarations

* `BraidInterpretation.braidSteps`, `ColoredBraid.interp`.
* `ColoredBraid.interpMap_of_braid_eq_σ`, `ColoredBraid.interp_map_braiding_of_of`: the
  interpretation of a generator is the braiding of `C`.

## Size, choice and computability

`C : Type u₁` with morphisms in `Type v₁`, and `A : Type u`; the three universes are
independent. No definition is marked `noncomputable`. The key declarations depend on `propext`,
`Classical.choice` and `Quot.sound`.
-/

@[expose] public section

namespace ProjectEpisteme

open CategoryTheory MonoidalCategory BraidedCategory

universe v₁ u₁ u

namespace BraidInterpretation

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C]

/-! ## Exchanging the first two factors of a right-nested tensor product -/

section Swap

variable [BraidedCategory C]

/-- The braiding of the first two factors of `X ⊗ (Y ⊗ W)`. -/
def swapHom (X Y W : C) : X ⊗ (Y ⊗ W) ⟶ Y ⊗ (X ⊗ W) :=
  (α_ X Y W).inv ≫ (β_ X Y).hom ▷ W ≫ (α_ Y X W).hom

/-- The inverse braiding of the first two factors of `X ⊗ (Y ⊗ W)`. -/
def swapInv (X Y W : C) : X ⊗ (Y ⊗ W) ⟶ Y ⊗ (X ⊗ W) :=
  (α_ X Y W).inv ≫ (β_ Y X).inv ▷ W ≫ (α_ Y X W).hom

@[reassoc (attr := simp)]
theorem swapHom_swapInv (X Y W : C) : swapHom X Y W ≫ swapInv Y X W = 𝟙 _ := by
  simp [swapHom, swapInv]

@[reassoc (attr := simp)]
theorem swapInv_swapHom (X Y W : C) : swapInv X Y W ≫ swapHom Y X W = 𝟙 _ := by
  simp [swapHom, swapInv]

/-- `swapHom` is natural in the third factor. -/
@[reassoc]
theorem swapHom_naturality (X Y : C) {W W' : C} (f : W ⟶ W') :
    swapHom X Y W ≫ Y ◁ X ◁ f = X ◁ Y ◁ f ≫ swapHom X Y W' := by
  simp only [swapHom, Category.assoc]
  rw [← associator_naturality_right, ← whisker_exchange_assoc,
    ← associator_inv_naturality_right_assoc]

/-- `swapInv` is natural in the third factor. -/
@[reassoc]
theorem swapInv_naturality (X Y : C) {W W' : C} (f : W ⟶ W') :
    swapInv X Y W ≫ Y ◁ X ◁ f = X ◁ Y ◁ f ≫ swapInv X Y W' := by
  simp only [swapInv, Category.assoc]
  rw [← associator_naturality_right, ← whisker_exchange_assoc,
    ← associator_inv_naturality_right_assoc]

/-- The Yang–Baxter equation for the first three factors of `X ⊗ (Y ⊗ (Z ⊗ W))`. -/
theorem swapHom_yang_baxter (X Y Z W : C) :
    swapHom X Y (Z ⊗ W) ≫ Y ◁ swapHom X Z W ≫ swapHom Y Z (X ⊗ W) =
      X ◁ swapHom Y Z W ≫ swapHom X Z (Y ⊗ W) ≫ Z ◁ swapHom X Y W := by
  simp only [swapHom]
  calc _ = 𝟙 _ ⊗≫ ((α_ X Y Z).inv ≫ (β_ X Y).hom ▷ Z ≫ (α_ Y X Z).hom ≫ Y ◁ (β_ X Z).hom ≫
          (α_ Y Z X).inv ≫ (β_ Y Z).hom ▷ X ≫ (α_ Z Y X).hom) ▷ W ⊗≫ 𝟙 _ := by monoidal
    _ = 𝟙 _ ⊗≫ (X ◁ (β_ Y Z).hom ≫ (α_ X Z Y).inv ≫ (β_ X Z).hom ▷ Y ≫ (α_ Z X Y).hom ≫
          Z ◁ (β_ X Y).hom) ▷ W ⊗≫ 𝟙 _ := by rw [yang_baxter]
    _ = _ := by monoidal

end Swap

/-! ## Tensor products of lists and steps between them -/

variable {A : Type u} (F : A → C)

/-- The tensor product of the objects `F a` for the letters `a` of a list, nested to the right and
ending with the unit: `F a₀ ⊗ (F a₁ ⊗ (⋯ ⊗ (F aₙ ⊗ 𝟙_ C)))`. It is reducible, so that the
tensor product of `a :: l` is seen as `F a ⊗ tensorList F l` by `rw`, by `simp` and by the
coherence tactics. -/
@[reducible]
def tensorList : List A → C
  | [] => 𝟙_ C
  | a :: l => F a ⊗ tensorList l

@[simp]
theorem tensorList_nil : tensorList F [] = 𝟙_ C :=
  rfl

@[simp]
theorem tensorList_cons (a : A) (l : List A) : tensorList F (a :: l) = F a ⊗ tensorList F l :=
  rfl

/-- The list with the entries at positions `i` and `i + 1` exchanged. A list that is too short is
left unchanged. -/
def swapAt : ℕ → List A → List A
  | 0, a :: b :: l => b :: a :: l
  | i + 1, a :: l => a :: swapAt i l
  | _, l => l

@[simp]
theorem length_swapAt : ∀ (i : ℕ) (l : List A), (swapAt i l).length = l.length
  | 0, [] => rfl
  | 0, [_] => rfl
  | 0, _ :: _ :: _ => rfl
  | _ + 1, [] => rfl
  | i + 1, _ :: l => congrArg (· + 1) (length_swapAt i l)

/-- The entries of `swapAt i l`, when the list is long enough for the exchange. -/
theorem getElem?_swapAt : ∀ (i : ℕ) (l : List A) (_ : i + 1 < l.length) (k : ℕ),
    (swapAt i l)[k]? = if k = i then l[i + 1]? else if k = i + 1 then l[i]? else l[k]?
  | 0, a :: b :: l, _, k => by
    rcases k with _ | _ | k <;> simp [swapAt]
  | i + 1, a :: l, h, k => by
    rcases k with _ | k
    · simp [swapAt]
    · have ih := getElem?_swapAt i l (by simpa using h) k
      simp only [swapAt, List.getElem?_cons_succ, ih, Nat.add_right_cancel_iff]
  | 0, [], h, _ => absurd h (by simp)
  | 0, [_], h, _ => absurd h (by simp)
  | _ + 1, [], h, _ => absurd h (by simp)

/-- Exchanging two adjacent entries of the list of a function is composing the function with the
adjacent transposition. -/
theorem swapAt_ofFn {n : ℕ} (c : Fin n → A) (i : Fin (n - 1)) :
    swapAt i.val (List.ofFn c) = List.ofFn (c ∘ BraidGroup.adjSwap i) := by
  have hi : i.val + 1 < n := by omega
  apply List.ext_getElem?
  intro k
  rw [getElem?_swapAt i.val (List.ofFn c) (by simpa using hi) k]
  simp only [List.getElem?_ofFn, Function.comp_apply]
  by_cases h1 : k = i.val
  · subst h1
    simp [hi, BraidGroup.adjSwap, show i.val < n by omega]
  · by_cases h2 : k = i.val + 1
    · subst h2
      simp [hi, BraidGroup.adjSwap, show i.val < n by omega]
    · simp only [h1, h2, ite_false]
      by_cases hk : k < n
      · simp only [hk, dite_true]
        rw [BraidGroup.adjSwap, Equiv.swap_apply_of_ne_of_ne (by simpa [Fin.ext_iff] using h1)
          (by simpa [Fin.ext_iff] using h2)]
      · simp only [hk, dite_false]

/-- A morphism from the tensor product of a list to the tensor product of another list of the
same length. -/
structure Step (l : List A) where
  /-- The list at the end of the step. -/
  target : List A
  /-- The step keeps the length. -/
  length_eq : target.length = l.length
  /-- The morphism between the tensor products. -/
  hom : tensorList F l ⟶ tensorList F target

namespace Step

variable {F}

/-- Steps with the same target and the same morphism are equal. -/
theorem ext_heq {l : List A} {s t : Step F l} (h : s.target = t.target)
    (h' : HEq s.hom t.hom) : s = t := by
  obtain ⟨st, sl, sh⟩ := s
  obtain ⟨tt, tl, th⟩ := t
  obtain rfl : st = tt := h
  obtain rfl : sh = th := eq_of_heq h'
  rfl

variable (F) in
/-- The step that does nothing. -/
protected abbrev id (l : List A) : Step F l :=
  ⟨l, rfl, 𝟙 _⟩

/-- A step followed by a step from its target. -/
abbrev comp {l : List A} (s : Step F l) (t : Step F s.target) : Step F l :=
  ⟨t.target, t.length_eq.trans s.length_eq, s.hom ≫ t.hom⟩

/-- A step on the tail of a list, with the head left in place. -/
abbrev cons (a : A) {l : List A} (s : Step F l) : Step F (a :: l) :=
  ⟨a :: s.target, congrArg (· + 1) s.length_eq, F a ◁ s.hom⟩

@[simp] theorem id_target (l : List A) : (Step.id F l).target = l := rfl

@[simp] theorem id_hom (l : List A) : (Step.id F l).hom = 𝟙 _ := rfl

@[simp]
theorem comp_target {l : List A} (s : Step F l) (t : Step F s.target) :
    (s.comp t).target = t.target :=
  rfl

@[simp]
theorem comp_hom {l : List A} (s : Step F l) (t : Step F s.target) :
    (s.comp t).hom = s.hom ≫ t.hom :=
  rfl

@[simp]
theorem cons_target (a : A) {l : List A} (s : Step F l) : (s.cons a).target = a :: s.target :=
  rfl

@[simp]
theorem cons_hom (a : A) {l : List A} (s : Step F l) : (s.cons a).hom = F a ◁ s.hom :=
  rfl

theorem cons_id (a : A) (l : List A) : (Step.id F l).cons a = Step.id F (a :: l) :=
  ext_heq rfl (heq_of_eq (MonoidalCategory.whiskerLeft_id (F a) (tensorList F l)))

theorem cons_comp (a : A) {l : List A} (s : Step F l) (t : Step F s.target) :
    (s.cons a).comp (t.cons a) = (s.comp t).cons a :=
  ext_heq rfl (heq_of_eq (MonoidalCategory.whiskerLeft_comp (F a) s.hom t.hom).symm)

theorem cons_comp_comp (a : A) {l : List A} (s : Step F l) (t : Step F s.target)
    (u : Step F t.target) :
    ((s.cons a).comp (t.cons a)).comp (u.cons a) = ((s.comp t).comp u).cons a :=
  ext_heq rfl (heq_of_eq
    (show (F a ◁ s.hom ≫ F a ◁ t.hom) ≫ F a ◁ u.hom = F a ◁ ((s.hom ≫ t.hom) ≫ u.hom) by
      rw [MonoidalCategory.whiskerLeft_comp, MonoidalCategory.whiskerLeft_comp]))

/-- The morphism of a step, as a morphism to the tensor product of a list that is equal to the
target of the step. -/
def toHom {l l' : List A} (s : Step F l) (h : s.target = l') :
    tensorList F l ⟶ tensorList F l' :=
  s.hom ≫ eqToHom (congrArg (tensorList F) h)

theorem toHom_congr {l l' : List A} {s t : Step F l} (e : s = t) (h : s.target = l') :
    s.toHom h = t.toHom (e ▸ h) := by
  subst e
  rfl

@[simp]
theorem toHom_id (l : List A) : (Step.id F l).toHom rfl = 𝟙 _ := by
  simp [toHom]

theorem toHom_comp {l l' : List A} (s : Step F l) (t : Step F s.target) (h : t.target = l') :
    (s.comp t).toHom h = s.hom ≫ t.toHom h := by
  simp [toHom]

end Step

/-! ## Families of steps -/

/-- A choice of a step out of every list of length `n`. The families form a monoid: the product
`f * g` follows `f` and then `g`. -/
@[ext]
structure StepFamily (n : ℕ) where
  /-- The step out of a list of length `n`. -/
  step : ∀ l : List A, l.length = n → Step F l

instance (n : ℕ) : Monoid (StepFamily F n) where
  one := ⟨fun l _ ↦ Step.id F l⟩
  mul f g := ⟨fun l h ↦ (f.step l h).comp (g.step (f.step l h).target
    ((f.step l h).length_eq.trans h))⟩
  mul_assoc _ _ _ := StepFamily.ext (by
    funext l h
    exact Step.ext_heq rfl (heq_of_eq (Category.assoc _ _ _)))
  one_mul _ := StepFamily.ext (by
    funext l h
    exact Step.ext_heq rfl (heq_of_eq (Category.id_comp _)))
  mul_one _ := StepFamily.ext (by
    funext l h
    exact Step.ext_heq rfl (heq_of_eq (Category.comp_id _)))

theorem StepFamily.one_step {n : ℕ} (l : List A) (h : l.length = n) :
    (1 : StepFamily F n).step l h = Step.id F l :=
  rfl

theorem StepFamily.mul_step {n : ℕ} (f g : StepFamily F n) (l : List A) (h : l.length = n) :
    (f * g).step l h =
      (f.step l h).comp (g.step (f.step l h).target ((f.step l h).length_eq.trans h)) :=
  rfl

/-- A family of steps at two equal lists: the morphisms agree up to the identification of the
tensor products. -/
theorem StepFamily.eqToHom_comp_toHom {n : ℕ} (φ : StepFamily F n) {l₁ l₂ l' : List A}
    (e : l₁ = l₂) (h₂ : l₂.length = n) (ht : (φ.step l₂ h₂).target = l') :
    eqToHom (congrArg (tensorList F) e) ≫ (φ.step l₂ h₂).toHom ht =
      (φ.step l₁ (e ▸ h₂)).toHom (by subst e; exact ht) := by
  subst e
  simp

/-! ## The braiding steps and the relations between them -/

section Braided

variable [BraidedCategory C]

/-- The braiding of the factors at positions `i` and `i + 1` of the tensor product of a list. On
a list that is too short it is the step that does nothing. -/
def swapStep : (i : ℕ) → (l : List A) → Step F l
  | 0, a :: b :: l => ⟨b :: a :: l, rfl, swapHom (F a) (F b) (tensorList F l)⟩
  | i + 1, a :: l => (swapStep i l).cons a
  | _, l => Step.id F l

/-- The inverse braiding of the factors at positions `i` and `i + 1`. -/
def swapStep' : (i : ℕ) → (l : List A) → Step F l
  | 0, a :: b :: l => ⟨b :: a :: l, rfl, swapInv (F a) (F b) (tensorList F l)⟩
  | i + 1, a :: l => (swapStep' i l).cons a
  | _, l => Step.id F l

theorem swapStep_target : ∀ (i : ℕ) (l : List A), (swapStep F i l).target = swapAt i l
  | 0, [] => rfl
  | 0, [_] => rfl
  | 0, _ :: _ :: _ => rfl
  | _ + 1, [] => rfl
  | i + 1, a :: l => congrArg (a :: ·) (swapStep_target i l)

theorem swapStep'_target : ∀ (i : ℕ) (l : List A), (swapStep' F i l).target = swapAt i l
  | 0, [] => rfl
  | 0, [_] => rfl
  | 0, _ :: _ :: _ => rfl
  | _ + 1, [] => rfl
  | i + 1, a :: l => congrArg (a :: ·) (swapStep'_target i l)

/-- The braiding step followed by the inverse braiding step does nothing. -/
theorem swapStep_comp_swapStep' : ∀ (i : ℕ) (l : List A),
    (swapStep F i l).comp (swapStep' F i (swapStep F i l).target) = Step.id F l
  | 0, [] => Step.ext_heq rfl (heq_of_eq (Category.id_comp _))
  | 0, [_] => Step.ext_heq rfl (heq_of_eq (Category.id_comp _))
  | 0, a :: b :: l =>
    Step.ext_heq rfl (heq_of_eq (swapHom_swapInv (F a) (F b) (tensorList F l)))
  | _ + 1, [] => Step.ext_heq rfl (heq_of_eq (Category.id_comp _))
  | i + 1, a :: l => by
    change ((swapStep F i l).cons a).comp ((swapStep' F i (swapStep F i l).target).cons a) = _
    rw [Step.cons_comp, swapStep_comp_swapStep' i l, Step.cons_id]

/-- The inverse braiding step followed by the braiding step does nothing. -/
theorem swapStep'_comp_swapStep : ∀ (i : ℕ) (l : List A),
    (swapStep' F i l).comp (swapStep F i (swapStep' F i l).target) = Step.id F l
  | 0, [] => Step.ext_heq rfl (heq_of_eq (Category.id_comp _))
  | 0, [_] => Step.ext_heq rfl (heq_of_eq (Category.id_comp _))
  | 0, a :: b :: l =>
    Step.ext_heq rfl (heq_of_eq (swapInv_swapHom (F a) (F b) (tensorList F l)))
  | _ + 1, [] => Step.ext_heq rfl (heq_of_eq (Category.id_comp _))
  | i + 1, a :: l => by
    change ((swapStep' F i l).cons a).comp ((swapStep F i (swapStep' F i l).target).cons a) = _
    rw [Step.cons_comp, swapStep'_comp_swapStep i l, Step.cons_id]

/-- Braiding steps at distant positions commute. -/
theorem swapStep_comm : ∀ (i j : ℕ) (_ : i + 1 < j) (l : List A),
    (swapStep F i l).comp (swapStep F j (swapStep F i l).target) =
      (swapStep F j l).comp (swapStep F i (swapStep F j l).target)
  | 0, _ + 2, _, [] => rfl
  | 0, _ + 2, _, [_] =>
    Step.ext_heq rfl (heq_of_eq ((Category.id_comp _).trans (Category.comp_id _).symm))
  | 0, j + 2, _, a :: b :: l =>
    Step.ext_heq rfl (heq_of_eq (swapHom_naturality (F a) (F b) (swapStep F j l).hom))
  | _ + 1, _ + 1, _, [] => rfl
  | i + 1, j + 1, h, a :: l => by
    change ((swapStep F i l).cons a).comp ((swapStep F j (swapStep F i l).target).cons a) =
      ((swapStep F j l).cons a).comp ((swapStep F i (swapStep F j l).target).cons a)
    rw [Step.cons_comp, Step.cons_comp, swapStep_comm i j (by omega) l]
  | 0, 0, h, _ => absurd h (by omega)
  | 0, 1, h, _ => absurd h (by omega)
  | _ + 1, 0, h, _ => absurd h (by omega)

/-- The braid relation for the braiding steps at adjacent positions, on a list that is long
enough for both. -/
theorem swapStep_braid : ∀ (i : ℕ) (l : List A) (_ : i + 3 ≤ l.length),
    ((swapStep F i l).comp (swapStep F (i + 1) (swapStep F i l).target)).comp
        (swapStep F i (swapStep F (i + 1) (swapStep F i l).target).target) =
      ((swapStep F (i + 1) l).comp (swapStep F i (swapStep F (i + 1) l).target)).comp
        (swapStep F (i + 1) (swapStep F i (swapStep F (i + 1) l).target).target)
  | 0, a :: b :: c :: l, _ =>
    Step.ext_heq rfl (heq_of_eq ((Category.assoc _ _ _).trans
      ((swapHom_yang_baxter (F a) (F b) (F c) (tensorList F l)).trans
        (Category.assoc _ _ _).symm)))
  | i + 1, a :: l, h => by
    have ih := swapStep_braid i l (by simpa using h)
    change (((swapStep F i l).cons a).comp
        ((swapStep F (i + 1) (swapStep F i l).target).cons a)).comp
        ((swapStep F i (swapStep F (i + 1) (swapStep F i l).target).target).cons a) =
      (((swapStep F (i + 1) l).cons a).comp
        ((swapStep F i (swapStep F (i + 1) l).target).cons a)).comp
        ((swapStep F (i + 1) (swapStep F i (swapStep F (i + 1) l).target).target).cons a)
    rw [Step.cons_comp_comp, Step.cons_comp_comp, ih]
  | 0, [], h => absurd h (by simp)
  | 0, [_], h => absurd h (by simp)
  | 0, [_, _], h => absurd h (by simp)
  | _ + 1, [], h => absurd h (by simp)

/-! ## The homomorphism from the braid group -/

/-- The braiding steps at position `i`, as an invertible family. -/
def genUnit (n i : ℕ) : (StepFamily F n)ˣ where
  val := ⟨fun l _ ↦ swapStep F i l⟩
  inv := ⟨fun l _ ↦ swapStep' F i l⟩
  val_inv := StepFamily.ext (by
    funext l h
    exact swapStep_comp_swapStep' F i l)
  inv_val := StepFamily.ext (by
    funext l h
    exact swapStep'_comp_swapStep F i l)

/-- The homomorphism from the braid group on `n` strands to the families of steps on lists of
length `n`. It sends `σ i` to the braiding of the factors at positions `i` and `i + 1`. The
braid relation holds by the Yang–Baxter equation, and distant generators commute because the
tensor product is a functor. -/
def braidSteps (n : ℕ) : BraidGroup n →* StepFamily F n :=
  (Units.coeHom (StepFamily F n)).comp
    (BraidGroup.lift (fun i ↦ genUnit F n i.val)
      (fun i j h ↦ Units.ext (StepFamily.ext (by
        funext l hl
        have key := swapStep_braid F i.val l (by omega)
        rw [h] at key
        exact key)))
      (fun i j h ↦ Units.ext (StepFamily.ext (by
        funext l hl
        exact swapStep_comm F i.val j.val h l))))

theorem braidSteps_σ {n : ℕ} (i : Fin (n - 1)) :
    braidSteps F n (BraidGroup.σ i) = ⟨fun l _ ↦ swapStep F i.val l⟩ := by
  rw [braidSteps, MonoidHom.comp_apply, BraidGroup.lift_σ]
  rfl

theorem braidSteps_σ_inv {n : ℕ} (i : Fin (n - 1)) :
    braidSteps F n (BraidGroup.σ i)⁻¹ = ⟨fun l _ ↦ swapStep' F i.val l⟩ := by
  rw [braidSteps, MonoidHom.comp_apply, map_inv, BraidGroup.lift_σ]
  rfl

theorem braidSteps_mul_σ_step {n : ℕ} (a : BraidGroup n) (i : Fin (n - 1)) (l : List A)
    (h : l.length = n) :
    (braidSteps F n (a * BraidGroup.σ i)).step l h =
      ((braidSteps F n a).step l h).comp
        (swapStep F i.val ((braidSteps F n a).step l h).target) := by
  rw [map_mul, braidSteps_σ]
  rfl

theorem braidSteps_mul_σ_inv_step {n : ℕ} (a : BraidGroup n) (i : Fin (n - 1)) (l : List A)
    (h : l.length = n) :
    (braidSteps F n (a * (BraidGroup.σ i)⁻¹)).step l h =
      ((braidSteps F n a).step l h).comp
        (swapStep' F i.val ((braidSteps F n a).step l h).target) := by
  rw [map_mul, braidSteps_σ_inv]
  rfl

/-- The steps of a braid do not depend on how its strand count is written. -/
theorem braidSteps_cast {m n : ℕ} (e : m = n) (b : BraidGroup m) (l : List A)
    (h : l.length = n) :
    (braidSteps F n (BraidGroup.cast e b)).step l h =
      (braidSteps F m b).step l (h.trans e.symm) := by
  subst e
  rfl

/-- The list at the end of the steps of a braid: the permutation of the braid, applied to the
positions. -/
theorem braidSteps_target_ofFn {n : ℕ} (b : BraidGroup n) (c : Fin n → A) :
    ((braidSteps F n b).step (List.ofFn c) List.length_ofFn).target =
      List.ofFn (c ∘ BraidGroup.toPerm n b) := by
  induction b using BraidGroup.induction_on' with
  | one =>
    rw [map_one, map_one]
    rfl
  | mul_σ a i ih =>
    rw [braidSteps_mul_σ_step, Step.comp_target, swapStep_target, ih, swapAt_ofFn, map_mul,
      BraidGroup.toPerm_σ]
    rfl
  | mul_σ_inv a i ih =>
    rw [braidSteps_mul_σ_inv_step, Step.comp_target, swapStep'_target, ih, swapAt_ofFn, map_mul,
      map_inv, BraidGroup.toPerm_σ, BraidGroup.adjSwap, Equiv.swap_inv]
    rfl

end Braided

end BraidInterpretation

/-! ## The interpretation functor -/

namespace ColoredBraid

open BraidInterpretation

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C] [BraidedCategory C]
  {A : Type u} (F : A → C)

/-- The steps of the braid of a morphism end at the target word. -/
theorem braidSteps_target_toList {X Y : ColoredBraid A} (f : X ⟶ Y) :
    ((braidSteps F X.len f.braid).step X.toList X.length_toList).target = Y.toList := by
  have h : X.color ∘ BraidGroup.toPerm X.len f.braid = Y.color ∘ Fin.cast f.len_eq :=
    funext fun i ↦ (f.color_eq i).symm
  refine (braidSteps_target_ofFn F f.braid X.color).trans ?_
  rw [h, List.ofFn_congr f.len_eq]
  rfl

/-- The interpretation of a morphism of the colored braid category in a braided monoidal
category: the composite of the braidings along the braid. -/
def interpMap {X Y : ColoredBraid A} (f : X ⟶ Y) :
    tensorList F X.toList ⟶ tensorList F Y.toList :=
  ((braidSteps F X.len f.braid).step X.toList X.length_toList).toHom
    (braidSteps_target_toList F f)

/-- The interpretation of the colored braid category in a braided monoidal category `C`, for a
family `F : A → C` of objects: a word goes to the tensor product of its letters, nested to the
right, and a braid goes to the composite of the braidings along it. -/
def interp : ColoredBraid A ⥤ C where
  obj X := tensorList F X.toList
  map f := interpMap F f
  map_id X := by
    have e : (braidSteps F X.len (𝟙 X : X ⟶ X).braid).step X.toList X.length_toList =
        Step.id F X.toList := by
      rw [id_braid, map_one]
      rfl
    rw [interpMap, Step.toHom_congr e]
    exact Step.toHom_id X.toList
  map_comp {X Y Z} f g := by
    have e : (braidSteps F X.len (f ≫ g).braid).step X.toList X.length_toList =
        ((braidSteps F X.len f.braid).step X.toList X.length_toList).comp
          ((braidSteps F Y.len g.braid).step
            ((braidSteps F X.len f.braid).step X.toList X.length_toList).target
            ((braidSteps_target_toList F f).symm ▸ Y.length_toList)) := by
      rw [comp_braid, map_mul, StepFamily.mul_step, braidSteps_cast]
    rw [interpMap, Step.toHom_congr e, Step.toHom_comp, interpMap, interpMap,
      Step.toHom.eq_1 ((braidSteps F X.len f.braid).step X.toList X.length_toList),
      Category.assoc,
      StepFamily.eqToHom_comp_toHom F (braidSteps F Y.len g.braid)
        (braidSteps_target_toList F f) Y.length_toList (braidSteps_target_toList F g)]

@[simp]
theorem interp_obj (X : ColoredBraid A) : (interp F).obj X = tensorList F X.toList :=
  rfl

theorem interp_map {X Y : ColoredBraid A} (f : X ⟶ Y) : (interp F).map f = interpMap F f :=
  rfl

/-- The interpretation of a morphism whose braid is the generator `σ i`: the braiding of the
factors at positions `i` and `i + 1` of the tensor product of the source word. -/
theorem interpMap_of_braid_eq_σ {X Y : ColoredBraid A} (f : X ⟶ Y) (i : Fin (X.len - 1))
    (h : f.braid = BraidGroup.σ i) :
    interpMap F f = (swapStep F i.val X.toList).toHom
      (by rw [← braidSteps_target_toList F f, h, braidSteps_σ]) := by
  have e : (braidSteps F X.len f.braid).step X.toList X.length_toList =
      swapStep F i.val X.toList := by
    rw [h, braidSteps_σ]
  rw [interpMap, Step.toHom_congr e]

/-- The interpretation of the braiding of two letters is the braiding of their images, between
the right-nested tensor products `F a ⊗ (F b ⊗ 𝟙_ C)` and `F b ⊗ (F a ⊗ 𝟙_ C)`. -/
theorem interp_map_braiding_of_of (a b : A) :
    (interp F).map (β_ (of a) (of b)).hom = swapHom (F a) (F b) (𝟙_ C) := by
  rw [interp_map, interpMap_of_braid_eq_σ F (X := of a ⊗ of b) (β_ (of a) (of b)).hom
    (⟨0, Nat.one_pos⟩ : Fin ((of a ⊗ of b).len - 1)) (braiding_of_of_braid a b)]
  exact Category.comp_id _

end ColoredBraid

/-! ## Axiom audit -/

/-- info: 'ProjectEpisteme.BraidInterpretation.braidSteps' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms BraidInterpretation.braidSteps

/-- info: 'ProjectEpisteme.ColoredBraid.interp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms ColoredBraid.interp

end ProjectEpisteme
