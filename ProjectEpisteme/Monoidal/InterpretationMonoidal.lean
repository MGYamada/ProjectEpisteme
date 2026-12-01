/-
Copyright (c) 2026 Masahiko G. Yamada. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import ProjectEpisteme.Monoidal.Interpretation

/-!
# The interpretation of colored braids is a strong monoidal functor

Library layer of the Monoidal track, phase 2D of the design and Phase 3 of the Joyal–Street
roadmap (`docs/Project_Episteme_Joyal_Street_Coherence_Roadmap.md`, §2.3).

Source: A. Joyal and R. Street, "Braided monoidal categories", Macquarie Mathematics Report
860081 (1986), §4, proof of Theorem 4, p. 18. For a strict monoidal target the source puts
`φ(n) = Aⁿ` and says that the naturality of the equality `φ(m) φ(n) = φ(m + n)` follows from the
definition of addition of braids, by looking at the images of `h` and `k` separately. Here the
target is not strict, the equality is the isomorphism `appendIso`, and the two images are the
two lemmas `braidSteps_shift_zero_step` and `braidSteps_shift_step`. Ledger:
`docs/ledger/js/JS86.md`, row JS86-S4-04, which stays unreviewed.

For a braided monoidal category `C` and a family `F : A → C`, this file gives
`ColoredBraid.interp F` the structure of a strong monoidal functor
(`ColoredBraid.interpMonoidal`).

## Construction

* `appendIso F l l' : tensorList F l ⊗ tensorList F l' ≅ tensorList F (l ++ l')` moves the
  brackets to the right. It is associative (`appendIso_hom_assoc`) and its value at the empty
  list on the right is the right unitor (`appendIso_nil_right_hom`), up to the equalities of
  lists `List.append_assoc` and `List.append_nil`, which are not definitional.
* `Step.appendRight` and `Step.appendLeft` extend a step on a list to a concatenation, by the
  identity on the other block. The braiding step at a position of the left block is the
  extension of the step on that block (`swapStep_append_right`), and likewise on the right
  (`swapStep_append_left`).
* By induction along words, the steps of a braid placed on the first strands are the extension
  to the right of the steps of the braid (`braidSteps_shift_zero_step`), and the steps of a
  braid placed after `l₁.length` strands are the extension to the left
  (`braidSteps_shift_step`). These are the naturality of the tensorator in each variable
  (`interpMap_whiskerRight`, `interpMap_whiskerLeft`).
* The associator and the unitors of the colored braid category have identity braids, so their
  interpretations are identifications of tensor products (`interpMap_of_braid_eq_one`), and the
  associativity and unitality of the tensorator are the two properties of `appendIso`.

## Main declarations

* `BraidInterpretation.appendIso`.
* `ColoredBraid.interpμIso`, `ColoredBraid.interpεIso`, `ColoredBraid.interpCoreMonoidal`,
  `ColoredBraid.interpMonoidal`.

## Size, choice and computability

As in `Interpretation.lean`. No definition is marked `noncomputable`.
-/

@[expose] public section

namespace ProjectEpisteme

open CategoryTheory MonoidalCategory BraidedCategory

universe v₁ u₁ u

namespace BraidInterpretation

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C] {A : Type u} (F : A → C)

/-! ## The tensor product of a concatenation -/

/-- The comparison between the tensor product of two tensor products of lists and the tensor
product of the concatenation. It moves the brackets to the right and removes the unit that ends
the first product. -/
def appendIso : (l l' : List A) → (tensorList F l ⊗ tensorList F l' ≅ tensorList F (l ++ l'))
  | [], _ => λ_ _
  | a :: l, l' => α_ _ _ _ ≪≫ whiskerLeftIso (F a) (appendIso l l')

@[simp]
theorem appendIso_nil_hom (l' : List A) : (appendIso F [] l').hom = (λ_ _).hom :=
  rfl

@[simp]
theorem appendIso_nil_inv (l' : List A) : (appendIso F [] l').inv = (λ_ _).inv :=
  rfl

@[simp]
theorem appendIso_cons_hom (a : A) (l l' : List A) :
    (appendIso F (a :: l) l').hom =
      (α_ (F a) (tensorList F l) (tensorList F l')).hom ≫ F a ◁ (appendIso F l l').hom :=
  rfl

@[simp]
theorem appendIso_cons_inv (a : A) (l l' : List A) :
    (appendIso F (a :: l) l').inv =
      F a ◁ (appendIso F l l').inv ≫ (α_ (F a) (tensorList F l) (tensorList F l')).inv :=
  rfl

/-- The comparison is compatible with an equality of the first list. -/
@[reassoc]
theorem eqToHom_whiskerRight_comp_appendIso_hom {l₁ l₁' : List A} (e : l₁ = l₁') (l₂ : List A) :
    eqToHom (congrArg (tensorList F) e) ▷ tensorList F l₂ ≫ (appendIso F l₁' l₂).hom =
      (appendIso F l₁ l₂).hom ≫ eqToHom (congrArg (fun l ↦ tensorList F (l ++ l₂)) e) := by
  subst e
  simp

/-- The comparison is compatible with an equality of the second list. -/
@[reassoc]
theorem whiskerLeft_eqToHom_comp_appendIso_hom (l₁ : List A) {l₂ l₂' : List A} (e : l₂ = l₂') :
    tensorList F l₁ ◁ eqToHom (congrArg (tensorList F) e) ≫ (appendIso F l₁ l₂').hom =
      (appendIso F l₁ l₂).hom ≫ eqToHom (congrArg (fun l ↦ tensorList F (l₁ ++ l)) e) := by
  subst e
  simp

/-- The comparison is associative. -/
@[reassoc]
theorem appendIso_hom_assoc : ∀ l₁ l₂ l₃ : List A,
    (appendIso F l₁ l₂).hom ▷ tensorList F l₃ ≫ (appendIso F (l₁ ++ l₂) l₃).hom ≫
        eqToHom (congrArg (tensorList F) (List.append_assoc l₁ l₂ l₃)) =
      (α_ (tensorList F l₁) (tensorList F l₂) (tensorList F l₃)).hom ≫
        tensorList F l₁ ◁ (appendIso F l₂ l₃).hom ≫ (appendIso F l₁ (l₂ ++ l₃)).hom
  | [], l₂, l₃ => by
    simp only [appendIso_nil_hom, List.nil_append, eqToHom_refl, Category.comp_id]
    monoidal
  | a :: l₁, l₂, l₃ => by
    have ih := appendIso_hom_assoc l₁ l₂ l₃
    have he : eqToHom (congrArg (tensorList F) (List.append_assoc (a :: l₁) l₂ l₃)) =
        F a ◁ eqToHom (congrArg (tensorList F) (List.append_assoc l₁ l₂ l₃)) :=
      (whiskerLeft_eqToHom _ _).symm
    rw [he]
    simp only [appendIso_cons_hom, List.cons_append]
    calc _ = 𝟙 _ ⊗≫ F a ◁ ((appendIso F l₁ l₂).hom ▷ tensorList F l₃ ≫
            (appendIso F (l₁ ++ l₂) l₃).hom ≫
            eqToHom (congrArg (tensorList F) (List.append_assoc l₁ l₂ l₃))) ⊗≫ 𝟙 _ := by
          monoidal
      _ = 𝟙 _ ⊗≫ F a ◁ ((α_ (tensorList F l₁) (tensorList F l₂) (tensorList F l₃)).hom ≫
            tensorList F l₁ ◁ (appendIso F l₂ l₃).hom ≫ (appendIso F l₁ (l₂ ++ l₃)).hom) ⊗≫
            𝟙 _ := by rw [ih]
      _ = _ := by monoidal

/-- The comparison with the empty list on the right is the right unitor. -/
theorem appendIso_nil_right_hom : ∀ l : List A,
    (appendIso F l []).hom ≫ eqToHom (congrArg (tensorList F) (List.append_nil l)) =
      (ρ_ (tensorList F l)).hom
  | [] => by
    simp only [appendIso_nil_hom, eqToHom_refl, Category.comp_id]
    monoidal
  | a :: l => by
    have ih := appendIso_nil_right_hom l
    have he : eqToHom (congrArg (tensorList F) (List.append_nil (a :: l))) =
        F a ◁ eqToHom (congrArg (tensorList F) (List.append_nil l)) :=
      (whiskerLeft_eqToHom _ _).symm
    rw [he, appendIso_cons_hom, Category.assoc, ← MonoidalCategory.whiskerLeft_comp, ih]
    exact (rightUnitor_tensor_hom _ _).symm

/-! ## Steps on a block of a concatenation -/

namespace Step

variable {F}

/-- A step on a list, extended by the identity on a list on its right. -/
abbrev appendRight {l₁ : List A} (s : Step F l₁) (l₂ : List A) : Step F (l₁ ++ l₂) :=
  ⟨s.target ++ l₂, by rw [List.length_append, List.length_append, s.length_eq],
    (appendIso F l₁ l₂).inv ≫ s.hom ▷ tensorList F l₂ ≫ (appendIso F s.target l₂).hom⟩

/-- A step on a list, extended by the identity on a list on its left. -/
abbrev appendLeft (l₁ : List A) {l₂ : List A} (s : Step F l₂) : Step F (l₁ ++ l₂) :=
  ⟨l₁ ++ s.target, by rw [List.length_append, List.length_append, s.length_eq],
    (appendIso F l₁ l₂).inv ≫ tensorList F l₁ ◁ s.hom ≫ (appendIso F l₁ s.target).hom⟩

theorem appendRight_id (l₁ l₂ : List A) :
    (Step.id F l₁).appendRight l₂ = Step.id F (l₁ ++ l₂) :=
  ext_heq rfl (heq_of_eq
    (show (appendIso F l₁ l₂).inv ≫ 𝟙 (tensorList F l₁) ▷ tensorList F l₂ ≫
        (appendIso F l₁ l₂).hom = 𝟙 _ by simp))

theorem appendRight_comp {l₁ : List A} (s : Step F l₁) (t : Step F s.target) (l₂ : List A) :
    (s.appendRight l₂).comp (t.appendRight l₂) = (s.comp t).appendRight l₂ :=
  ext_heq rfl (heq_of_eq
    (show ((appendIso F l₁ l₂).inv ≫ s.hom ▷ tensorList F l₂ ≫ (appendIso F s.target l₂).hom) ≫
        (appendIso F s.target l₂).inv ≫ t.hom ▷ tensorList F l₂ ≫
          (appendIso F t.target l₂).hom =
      (appendIso F l₁ l₂).inv ≫ (s.hom ≫ t.hom) ▷ tensorList F l₂ ≫
        (appendIso F t.target l₂).hom by simp))

theorem appendRight_cons (a : A) {l₁ : List A} (s : Step F l₁) (l₂ : List A) :
    (s.cons a).appendRight l₂ = (s.appendRight l₂).cons a :=
  ext_heq rfl (heq_of_eq
    (show (appendIso F (a :: l₁) l₂).inv ≫ (F a ◁ s.hom) ▷ tensorList F l₂ ≫
        (appendIso F (a :: s.target) l₂).hom =
      F a ◁ ((appendIso F l₁ l₂).inv ≫ s.hom ▷ tensorList F l₂ ≫
        (appendIso F s.target l₂).hom) by
      simp only [appendIso_cons_hom, appendIso_cons_inv]
      monoidal))

theorem appendLeft_id (l₁ l₂ : List A) :
    (Step.id F l₂).appendLeft l₁ = Step.id F (l₁ ++ l₂) :=
  ext_heq rfl (heq_of_eq
    (show (appendIso F l₁ l₂).inv ≫ tensorList F l₁ ◁ 𝟙 (tensorList F l₂) ≫
        (appendIso F l₁ l₂).hom = 𝟙 _ by simp))

theorem appendLeft_comp (l₁ : List A) {l₂ : List A} (s : Step F l₂) (t : Step F s.target) :
    (s.appendLeft l₁).comp (t.appendLeft l₁) = (s.comp t).appendLeft l₁ :=
  ext_heq rfl (heq_of_eq
    (show ((appendIso F l₁ l₂).inv ≫ tensorList F l₁ ◁ s.hom ≫ (appendIso F l₁ s.target).hom) ≫
        (appendIso F l₁ s.target).inv ≫ tensorList F l₁ ◁ t.hom ≫
          (appendIso F l₁ t.target).hom =
      (appendIso F l₁ l₂).inv ≫ tensorList F l₁ ◁ (s.hom ≫ t.hom) ≫
        (appendIso F l₁ t.target).hom by simp))

theorem appendLeft_nil {l₂ : List A} (s : Step F l₂) : s.appendLeft [] = s :=
  ext_heq rfl (heq_of_eq
    (show (appendIso F [] l₂).inv ≫ tensorList F [] ◁ s.hom ≫ (appendIso F [] s.target).hom =
        s.hom by
      simp only [appendIso_nil_hom, appendIso_nil_inv]
      monoidal))

theorem appendLeft_cons (a : A) (l₁ : List A) {l₂ : List A} (s : Step F l₂) :
    s.appendLeft (a :: l₁) = (s.appendLeft l₁).cons a :=
  ext_heq rfl (heq_of_eq
    (show (appendIso F (a :: l₁) l₂).inv ≫ tensorList F (a :: l₁) ◁ s.hom ≫
        (appendIso F (a :: l₁) s.target).hom =
      F a ◁ ((appendIso F l₁ l₂).inv ≫ tensorList F l₁ ◁ s.hom ≫
        (appendIso F l₁ s.target).hom) by
      simp only [appendIso_cons_hom, appendIso_cons_inv]
      monoidal))

theorem toHom_trans {l l' l'' : List A} (s : Step F l) (h : s.target = l') (e : l' = l'') :
    s.toHom (h.trans e) = s.toHom h ≫ eqToHom (congrArg (tensorList F) e) := by
  subst h e
  simp [toHom]

theorem appendRight_toHom {l₁ l' : List A} (s : Step F l₁) (l₂ : List A) (h : s.target = l') :
    (s.appendRight l₂).toHom (congrArg (· ++ l₂) h) =
      (appendIso F l₁ l₂).inv ≫ s.toHom h ▷ tensorList F l₂ ≫ (appendIso F l' l₂).hom := by
  subst h
  simp [toHom]

theorem appendLeft_toHom (l₁ : List A) {l₂ l' : List A} (s : Step F l₂) (h : s.target = l') :
    (s.appendLeft l₁).toHom (congrArg (l₁ ++ ·) h) =
      (appendIso F l₁ l₂).inv ≫ tensorList F l₁ ◁ s.toHom h ≫ (appendIso F l₁ l').hom := by
  subst h
  simp [toHom]

end Step

/-! ## The braiding steps on a block of a concatenation -/

section Braided

variable [BraidedCategory C]

/-- The braiding of the first two factors, with one more factor on the right. -/
@[reassoc]
theorem swapHom_whiskerRight (X Y W Z : C) :
    swapHom X Y W ▷ Z ≫ (α_ Y (X ⊗ W) Z).hom ≫ Y ◁ (α_ X W Z).hom =
      (α_ X (Y ⊗ W) Z).hom ≫ X ◁ (α_ Y W Z).hom ≫ swapHom X Y (W ⊗ Z) := by
  simp only [swapHom]
  monoidal

/-- The inverse braiding of the first two factors, with one more factor on the right. -/
@[reassoc]
theorem swapInv_whiskerRight (X Y W Z : C) :
    swapInv X Y W ▷ Z ≫ (α_ Y (X ⊗ W) Z).hom ≫ Y ◁ (α_ X W Z).hom =
      (α_ X (Y ⊗ W) Z).hom ≫ X ◁ (α_ Y W Z).hom ≫ swapInv X Y (W ⊗ Z) := by
  simp only [swapInv]
  monoidal

theorem appendIso_hom_comp_swapHom (a b : A) (l l₂ : List A) :
    (appendIso F (a :: b :: l) l₂).hom ≫ swapHom (F a) (F b) (tensorList F (l ++ l₂)) =
      swapHom (F a) (F b) (tensorList F l) ▷ tensorList F l₂ ≫
        (appendIso F (b :: a :: l) l₂).hom := by
  simp only [appendIso_cons_hom, MonoidalCategory.whiskerLeft_comp, Category.assoc]
  rw [← swapHom_naturality, ← swapHom_whiskerRight_assoc]

theorem appendIso_hom_comp_swapInv (a b : A) (l l₂ : List A) :
    (appendIso F (a :: b :: l) l₂).hom ≫ swapInv (F a) (F b) (tensorList F (l ++ l₂)) =
      swapInv (F a) (F b) (tensorList F l) ▷ tensorList F l₂ ≫
        (appendIso F (b :: a :: l) l₂).hom := by
  simp only [appendIso_cons_hom, MonoidalCategory.whiskerLeft_comp, Category.assoc]
  rw [← swapInv_naturality, ← swapInv_whiskerRight_assoc]

/-- The braiding step at a position inside the left block of a concatenation is the step on the
left block, extended to the right. -/
theorem swapStep_append_right : ∀ (i : ℕ) (l : List A) (_ : i + 1 < l.length) (l₂ : List A),
    swapStep F i (l ++ l₂) = (swapStep F i l).appendRight l₂
  | 0, a :: b :: l, _, l₂ => Step.ext_heq rfl (heq_of_eq
      (show swapHom (F a) (F b) (tensorList F (l ++ l₂)) =
          (appendIso F (a :: b :: l) l₂).inv ≫
            swapHom (F a) (F b) (tensorList F l) ▷ tensorList F l₂ ≫
              (appendIso F (b :: a :: l) l₂).hom by
        rw [← appendIso_hom_comp_swapHom, Iso.inv_hom_id_assoc]))
  | i + 1, a :: l, h, l₂ => by
    have ih := swapStep_append_right i l (by simpa using h) l₂
    change (swapStep F i (l ++ l₂)).cons a = ((swapStep F i l).cons a).appendRight l₂
    rw [ih, Step.appendRight_cons]
  | 0, [], h, _ => absurd h (by simp)
  | 0, [_], h, _ => absurd h (by simp)
  | _ + 1, [], h, _ => absurd h (by simp)

/-- The inverse braiding step at a position inside the left block of a concatenation. -/
theorem swapStep'_append_right : ∀ (i : ℕ) (l : List A) (_ : i + 1 < l.length) (l₂ : List A),
    swapStep' F i (l ++ l₂) = (swapStep' F i l).appendRight l₂
  | 0, a :: b :: l, _, l₂ => Step.ext_heq rfl (heq_of_eq
      (show swapInv (F a) (F b) (tensorList F (l ++ l₂)) =
          (appendIso F (a :: b :: l) l₂).inv ≫
            swapInv (F a) (F b) (tensorList F l) ▷ tensorList F l₂ ≫
              (appendIso F (b :: a :: l) l₂).hom by
        rw [← appendIso_hom_comp_swapInv, Iso.inv_hom_id_assoc]))
  | i + 1, a :: l, h, l₂ => by
    have ih := swapStep'_append_right i l (by simpa using h) l₂
    change (swapStep' F i (l ++ l₂)).cons a = ((swapStep' F i l).cons a).appendRight l₂
    rw [ih, Step.appendRight_cons]
  | 0, [], h, _ => absurd h (by simp)
  | 0, [_], h, _ => absurd h (by simp)
  | _ + 1, [], h, _ => absurd h (by simp)

/-- The braiding step at a position inside the right block of a concatenation is the step on the
right block, extended to the left. -/
theorem swapStep_append_left : ∀ (l₁ l₂ : List A) (j : ℕ),
    swapStep F (l₁.length + j) (l₁ ++ l₂) = (swapStep F j l₂).appendLeft l₁
  | [], l₂, j => by
    rw [show ([] : List A).length + j = j from Nat.zero_add j]
    exact (Step.appendLeft_nil _).symm
  | a :: l₁, l₂, j => by
    have ih := swapStep_append_left l₁ l₂ j
    rw [show (a :: l₁).length + j = l₁.length + j + 1 by simp only [List.length_cons]; omega]
    change (swapStep F (l₁.length + j) (l₁ ++ l₂)).cons a = _
    rw [ih, Step.appendLeft_cons]

/-- The inverse braiding step at a position inside the right block of a concatenation. -/
theorem swapStep'_append_left : ∀ (l₁ l₂ : List A) (j : ℕ),
    swapStep' F (l₁.length + j) (l₁ ++ l₂) = (swapStep' F j l₂).appendLeft l₁
  | [], l₂, j => by
    rw [show ([] : List A).length + j = j from Nat.zero_add j]
    exact (Step.appendLeft_nil _).symm
  | a :: l₁, l₂, j => by
    have ih := swapStep'_append_left l₁ l₂ j
    rw [show (a :: l₁).length + j = l₁.length + j + 1 by simp only [List.length_cons]; omega]
    change (swapStep' F (l₁.length + j) (l₁ ++ l₂)).cons a = _
    rw [ih, Step.appendLeft_cons]

/-! ## Braids on a block of a concatenation -/

/-- The steps of a braid placed on the first positions: on a concatenation whose left block has
the length of the braid, they are the steps of the braid on the left block, extended to the
right. -/
theorem braidSteps_shift_zero_step {m N : ℕ} (hN : 0 + m ≤ N) (b : BraidGroup m)
    (l₁ l₂ : List A) (h₁ : l₁.length = m) (h : (l₁ ++ l₂).length = N) :
    (braidSteps F N (BraidGroup.shift 0 hN b)).step (l₁ ++ l₂) h =
      ((braidSteps F m b).step l₁ h₁).appendRight l₂ := by
  induction b using BraidGroup.induction_on' with
  | one =>
    rw [map_one, map_one, map_one]
    exact (Step.appendRight_id l₁ l₂).symm
  | mul_σ a i ih =>
    rw [map_mul, BraidGroup.shift_σ, braidSteps_mul_σ_step, braidSteps_mul_σ_step, ih]
    have hi : i.val + 1 < ((braidSteps F m a).step l₁ h₁).target.length := by
      rw [Step.length_eq, h₁]
      omega
    refine (congrArg (Step.comp _) ?_).trans (Step.appendRight_comp _ _ l₂)
    simpa only [Nat.zero_add] using swapStep_append_right F i.val _ hi l₂
  | mul_σ_inv a i ih =>
    rw [map_mul, map_inv, BraidGroup.shift_σ, braidSteps_mul_σ_inv_step,
      braidSteps_mul_σ_inv_step, ih]
    have hi : i.val + 1 < ((braidSteps F m a).step l₁ h₁).target.length := by
      rw [Step.length_eq, h₁]
      omega
    refine (congrArg (Step.comp _) ?_).trans (Step.appendRight_comp _ _ l₂)
    simpa only [Nat.zero_add] using swapStep'_append_right F i.val _ hi l₂

/-- The steps of a braid placed after the positions of a list `l₁`: on a concatenation with
left block `l₁`, they are the steps of the braid on the right block, extended to the left. -/
theorem braidSteps_shift_step {n N : ℕ} (b : BraidGroup n) (l₁ l₂ : List A)
    (hN : l₁.length + n ≤ N) (h₂ : l₂.length = n) (h : (l₁ ++ l₂).length = N) :
    (braidSteps F N (BraidGroup.shift l₁.length hN b)).step (l₁ ++ l₂) h =
      ((braidSteps F n b).step l₂ h₂).appendLeft l₁ := by
  induction b using BraidGroup.induction_on' with
  | one =>
    rw [map_one, map_one, map_one]
    exact (Step.appendLeft_id l₁ l₂).symm
  | mul_σ a i ih =>
    rw [map_mul, BraidGroup.shift_σ, braidSteps_mul_σ_step, braidSteps_mul_σ_step, ih]
    exact (congrArg (Step.comp _) (swapStep_append_left F l₁ _ i.val)).trans
      (Step.appendLeft_comp l₁ _ _)
  | mul_σ_inv a i ih =>
    rw [map_mul, map_inv, BraidGroup.shift_σ, braidSteps_mul_σ_inv_step,
      braidSteps_mul_σ_inv_step, ih]
    exact (congrArg (Step.comp _) (swapStep'_append_left F l₁ _ i.val)).trans
      (Step.appendLeft_comp l₁ _ _)

/-- The morphism of the juxtaposition of a braid with straight strands on its right, on a list
equal to a concatenation: the morphism of the braid on the left block, tensored with the
identity of the right block. -/
theorem toHom_juxt_one {m n : ℕ} (b : BraidGroup m) {l₁ l₂ l' L L' : List A}
    (h₁ : l₁.length = m) (ht : ((braidSteps F m b).step l₁ h₁).target = l')
    (eL : L = l₁ ++ l₂) (eL' : l' ++ l₂ = L') (hL : L.length = m + n)
    (hT : ((braidSteps F (m + n) (BraidGroup.juxt b (1 : BraidGroup n))).step L hL).target = L') :
    ((braidSteps F (m + n) (BraidGroup.juxt b (1 : BraidGroup n))).step L hL).toHom hT =
      eqToHom (congrArg (tensorList F) eL) ≫ (appendIso F l₁ l₂).inv ≫
        ((braidSteps F m b).step l₁ h₁).toHom ht ▷ tensorList F l₂ ≫
          (appendIso F l' l₂).hom ≫ eqToHom (congrArg (tensorList F) eL') := by
  subst eL eL'
  have e : (braidSteps F (m + n) (BraidGroup.juxt b (1 : BraidGroup n))).step (l₁ ++ l₂) hL =
      ((braidSteps F m b).step l₁ h₁).appendRight l₂ := by
    rw [BraidGroup.juxt_one_right]
    exact braidSteps_shift_zero_step F _ b l₁ l₂ h₁ hL
  rw [Step.toHom_congr e, Step.appendRight_toHom _ l₂ ht]
  simp

/-- The morphism of the juxtaposition of straight strands with a braid on their right, on a list
equal to a concatenation: the identity of the left block, tensored with the morphism of the braid
on the right block. -/
theorem toHom_one_juxt {m n : ℕ} (b : BraidGroup n) {l₁ l₂ l' L L' : List A}
    (h₁ : l₁.length = m) (h₂ : l₂.length = n)
    (ht : ((braidSteps F n b).step l₂ h₂).target = l')
    (eL : L = l₁ ++ l₂) (eL' : l₁ ++ l' = L') (hL : L.length = m + n)
    (hT : ((braidSteps F (m + n) (BraidGroup.juxt (1 : BraidGroup m) b)).step L hL).target = L') :
    ((braidSteps F (m + n) (BraidGroup.juxt (1 : BraidGroup m) b)).step L hL).toHom hT =
      eqToHom (congrArg (tensorList F) eL) ≫ (appendIso F l₁ l₂).inv ≫
        tensorList F l₁ ◁ ((braidSteps F n b).step l₂ h₂).toHom ht ≫
          (appendIso F l₁ l').hom ≫ eqToHom (congrArg (tensorList F) eL') := by
  subst eL eL' h₁
  have e : (braidSteps F (l₁.length + n)
      (BraidGroup.juxt (1 : BraidGroup l₁.length) b)).step (l₁ ++ l₂) hL =
      ((braidSteps F n b).step l₂ h₂).appendLeft l₁ := by
    rw [BraidGroup.juxt_one_left]
    exact braidSteps_shift_step F b l₁ l₂ le_rfl h₂ hL
  rw [Step.toHom_congr e, Step.appendLeft_toHom l₁ _ ht]
  simp

end Braided

end BraidInterpretation

/-! ## The strong monoidal structure of the interpretation -/

namespace ColoredBraid

open BraidInterpretation

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C] [BraidedCategory C]
  {A : Type u} (F : A → C)

/-- The interpretation of a morphism whose braid is the identity is the identification of the
two tensor products. The associator and the unitors are such morphisms. -/
theorem interpMap_of_braid_eq_one {X Y : ColoredBraid A} (f : X ⟶ Y) (h : f.braid = 1)
    (e : X.toList = Y.toList) : interpMap F f = eqToHom (congrArg (tensorList F) e) := by
  have hs : (braidSteps F X.len f.braid).step X.toList X.length_toList =
      Step.id F X.toList := by
    rw [h, map_one]
    rfl
  rw [interpMap, Step.toHom_congr hs]
  simp [Step.toHom]

/-- The interpretation of `f ▷ Z` is the interpretation of `f`, tensored with the identity. -/
theorem interpMap_whiskerRight {X Y : ColoredBraid A} (f : X ⟶ Y) (Z : ColoredBraid A) :
    interpMap F (f ▷ Z) =
      eqToHom (congrArg (tensorList F) (toList_tensorObj X Z)) ≫
        (appendIso F X.toList Z.toList).inv ≫ interpMap F f ▷ tensorList F Z.toList ≫
          (appendIso F Y.toList Z.toList).hom ≫
            eqToHom (congrArg (tensorList F) (toList_tensorObj Y Z).symm) :=
  toHom_juxt_one F f.braid X.length_toList (braidSteps_target_toList F f)
    (toList_tensorObj X Z) (toList_tensorObj Y Z).symm (X ⊗ Z).length_toList
    (braidSteps_target_toList F (f ▷ Z))

/-- The interpretation of `Z ◁ f` is the identity, tensored with the interpretation of `f`. -/
theorem interpMap_whiskerLeft (Z : ColoredBraid A) {X Y : ColoredBraid A} (f : X ⟶ Y) :
    interpMap F (Z ◁ f) =
      eqToHom (congrArg (tensorList F) (toList_tensorObj Z X)) ≫
        (appendIso F Z.toList X.toList).inv ≫ tensorList F Z.toList ◁ interpMap F f ≫
          (appendIso F Z.toList Y.toList).hom ≫
            eqToHom (congrArg (tensorList F) (toList_tensorObj Z Y).symm) :=
  toHom_one_juxt F f.braid Z.length_toList X.length_toList (braidSteps_target_toList F f)
    (toList_tensorObj Z X) (toList_tensorObj Z Y).symm (Z ⊗ X).length_toList
    (braidSteps_target_toList F (Z ◁ f))

/-- The tensorator of the interpretation: the comparison of the tensor product of two tensor
products of words with the tensor product of their concatenation. -/
def interpμIso (X Y : ColoredBraid A) :
    (interp F).obj X ⊗ (interp F).obj Y ≅ (interp F).obj (X ⊗ Y) :=
  appendIso F X.toList Y.toList ≪≫
    eqToIso (congrArg (tensorList F) (toList_tensorObj X Y).symm)

/-- The unit of the interpretation: the empty word goes to the unit object. -/
def interpεIso : 𝟙_ C ≅ (interp F).obj (𝟙_ (ColoredBraid A)) :=
  eqToIso (congrArg (tensorList F) (toList_tensorUnit (A := A)).symm)

/-- The interpretation with its tensorator and unit satisfies the axioms of a monoidal
functor. -/
def interpCoreMonoidal : (interp F).CoreMonoidal where
  εIso := interpεIso F
  μIso := interpμIso F
  μIso_hom_natural_left f X' := by
    rw [interp_map, interp_map, interpMap_whiskerRight]
    simp [interpμIso]
  μIso_hom_natural_right X' f := by
    rw [interp_map, interp_map, interpMap_whiskerLeft]
    simp [interpμIso]
  associativity X Y Z := by
    rw [interp_map, interpMap_of_braid_eq_one F _ (associator_hom_braid X Y Z)
      (congrArg toList (tensorObj_assoc X Y Z))]
    simp only [interpμIso, Iso.trans_hom, eqToIso.hom, comp_whiskerRight,
      MonoidalCategory.whiskerLeft_comp, Category.assoc, interp_obj]
    rw [eqToHom_whiskerRight_comp_appendIso_hom_assoc F (toList_tensorObj X Y).symm Z.toList,
      whiskerLeft_eqToHom_comp_appendIso_hom_assoc F X.toList (toList_tensorObj Y Z).symm,
      ← appendIso_hom_assoc_assoc]
    simp only [eqToHom_trans]
  left_unitality X := by
    rw [interp_map, interpMap_of_braid_eq_one F _ (leftUnitor_hom_braid X)
      (congrArg toList (tensorUnit_tensorObj X))]
    simp only [interpμIso, interpεIso, Iso.trans_hom, eqToIso.hom, interp_obj, Category.assoc]
    rw [eqToHom_whiskerRight_comp_appendIso_hom_assoc F (toList_tensorUnit (A := A)).symm
      X.toList]
    simp
  right_unitality X := by
    rw [interp_map, interpMap_of_braid_eq_one F _ (rightUnitor_hom_braid X)
      (congrArg toList (tensorObj_tensorUnit X))]
    simp only [interpμIso, interpεIso, Iso.trans_hom, eqToIso.hom, interp_obj, Category.assoc]
    rw [whiskerLeft_eqToHom_comp_appendIso_hom_assoc F X.toList
      (toList_tensorUnit (A := A)).symm, ← appendIso_nil_right_hom]
    simp

/-- The interpretation of the colored braid category in a braided monoidal category is a strong
monoidal functor. -/
instance interpMonoidal : (interp F).Monoidal :=
  (interpCoreMonoidal F).toMonoidal

@[simp]
theorem interp_μ (X Y : ColoredBraid A) :
    Functor.LaxMonoidal.μ (interp F) X Y = (interpμIso F X Y).hom :=
  rfl

@[simp]
theorem interp_ε : Functor.LaxMonoidal.ε (interp F) = (interpεIso F).hom :=
  rfl

end ColoredBraid

/-! ## Axiom audit -/

/-- info: 'ProjectEpisteme.ColoredBraid.interpMonoidal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms ColoredBraid.interpMonoidal

end ProjectEpisteme
