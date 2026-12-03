/-
Copyright (c) 2026 Masahiko G. Yamada. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import ProjectEpisteme.Monoidal.InterpretationBraided

/-!
# The interpretation of colored braids along the letters is the identity

Library layer of the Monoidal track, phase 2D of the design and Phase 3 of the Joyal–Street
roadmap (`docs/Project_Episteme_Joyal_Street_Coherence_Roadmap.md`, §2.3).

Source: A. Joyal and R. Street, "Braided monoidal categories", Macquarie Mathematics Report
860081 (1986), §4, proof of Theorem 4, p. 18. The source uses two facts about the braid
category to find the values of a braided strict monoidal functor `φ` with `φ(1) = A`: an object
`n` is `1 + ⋯ + 1`, which forces `φ(n) = Aⁿ`, and `τ_i = 1_{i-1} + τ_1 + 1_{n-i-1}` with
`τ_1 = c_{1,1}`, which forces `φ(τ_i)`. Here the two facts are statements about the colored
braid category, for words in several colors: `word_toList` and `swapStep_hom_braid`. Ledger:
`docs/ledger/js/JS86.md`, row JS86-S4-04, which stays unreviewed.

The colored braid category is braided monoidal, so the interpretation of
`Monoidal/Interpretation.lean` applies to it and to the family `of : A → ColoredBraid A` of
one-letter words. This file proves that `interp of` is isomorphic to the identity functor by a
monoidal natural isomorphism (`ColoredBraid.interpOfIso`, `ColoredBraid.interpOfIso_isMonoidal`).

## Construction

* `word l` is the tensor product of the one-letter words of a list `l`, nested to the right and
  ending with the empty word. `word_toList : word X.toList = X` is an equality of words, because
  the tensor product of the colored braid category is concatenation.
* `swapStep_hom_braid`: the braiding step at position `i` of a word has the braid `gen i`, by
  recursion on `i` and on the word. At position `0` this is `crossing 1 1 = σ₀`, and a step
  after the first letter is a braid placed after the first strand.
* `braidSteps_hom_braid`: the steps of a braid `b` have the braid `b`, by induction on `b`.
  `interpMap_of_braid`: the interpretation of a morphism has the braid of that morphism.
* The components of `interpOfIso` are the identity arrows of the equalities `word_toList`. The
  tensorator of the interpretation has an identity braid (`appendIso_hom_braid`), which gives
  the monoidality.

## Main declarations

* `ColoredBraid.word`, `ColoredBraid.word_toList`.
* `ColoredBraid.swapStep_hom_braid`, `ColoredBraid.braidSteps_hom_braid`,
  `ColoredBraid.interpMap_of_braid`.
* `ColoredBraid.interpOfIso`, `ColoredBraid.interpOfIso_isMonoidal`.

## Size, choice and computability

As in `Interpretation.lean`. No definition is marked `noncomputable`.
-/

@[expose] public section

namespace ProjectEpisteme

open CategoryTheory MonoidalCategory BraidedCategory

universe u

namespace ColoredBraid

open BraidInterpretation

variable {A : Type u}

/-! ## Words as tensor products of letters -/

/-- The word with the letters of a list, as the tensor product of its one-letter words in the
colored braid category, nested to the right and ending with the empty word. -/
abbrev word (l : List A) : ColoredBraid A :=
  tensorList (of (A := A)) l

@[simp]
theorem toList_word : ∀ l : List A, (word l).toList = l
  | [] => rfl
  | a :: l => by
    change (of a ⊗ word l).toList = a :: l
    rw [toList_tensorObj, toList_of, toList_word l]
    rfl

@[simp]
theorem len_word (l : List A) : (word l).len = l.length := by
  rw [← length_toList, toList_word]

/-- Every word is the tensor product of its letters. -/
theorem word_toList (X : ColoredBraid A) : word X.toList = X :=
  equivList.injective (toList_word X.toList)

/-! ## The braids of the interpretation in the colored braid category itself -/

/-- The braid of the exchange of the first two factors of `X ⊗ (Y ⊗ W)` in the colored braid
category: the block crossing of `X` and `Y`, with straight strands for `W`. -/
theorem swapHom_braid (X Y W : ColoredBraid A) :
    (swapHom X Y W).braid = BraidGroup.cast (Nat.add_assoc X.len Y.len W.len)
      (BraidGroup.juxt (BraidGroup.crossing X.len Y.len) (1 : BraidGroup W.len)) := by
  simp only [swapHom, comp_braid, associator_inv_braid, associator_hom_braid,
    whiskerRight_braid, braiding_hom_braid, map_one, mul_one, one_mul]

/-- The braid of the braiding step at position `i` of a word is the generator `gen i`. -/
theorem swapStep_hom_braid : ∀ (i : ℕ) (l : List A),
    (swapStep (of (A := A)) i l).hom.braid = BraidGroup.gen i
  | 0, [] => (BraidGroup.gen_of_not_lt (by rw [len_word]; simp)).symm
  | 0, [_] => (BraidGroup.gen_of_not_lt (by rw [len_word]; simp)).symm
  | 0, a :: b :: l => by
    have h₀ : (BraidGroup.crossing (of a).len (of b).len :
        BraidGroup ((of a).len + (of b).len)) = BraidGroup.gen 0 :=
      BraidGroup.crossing_one_one.trans (BraidGroup.gen_of_lt (N := 2) Nat.one_lt_two).symm
    change (swapHom (of a) (of b) (word l)).braid = BraidGroup.gen 0
    rw [swapHom_braid, BraidGroup.juxt_one_right, h₀,
      BraidGroup.shift_gen 0 _ (show 0 + 1 < (of a).len + (of b).len from Nat.one_lt_two),
      BraidGroup.cast_gen]
  | _ + 1, [] => (BraidGroup.gen_of_not_lt (by rw [len_word]; simp)).symm
  | i + 1, a :: l => by
    have ih := swapStep_hom_braid i l
    have ha : (of a).len = 1 := rfl
    change BraidGroup.juxt (1 : BraidGroup (of a).len) (swapStep of i l).hom.braid =
      BraidGroup.gen (i + 1)
    rw [ih, BraidGroup.juxt_one_left]
    by_cases h : i + 1 < (word l).len
    · rw [BraidGroup.shift_gen _ le_rfl h]
      exact congrArg _ (Nat.add_comm 1 i)
    · rw [BraidGroup.gen_of_not_lt h, map_one,
        BraidGroup.gen_of_not_lt (show ¬ i + 1 + 1 < (of a).len + (word l).len by omega)]

/-- The braid of the steps of a braid `b`, in the colored braid category, is `b`. -/
theorem braidSteps_hom_braid {n : ℕ} (b : BraidGroup n) : ∀ (l : List A) (h : l.length = n),
    ((braidSteps (of (A := A)) n b).step l h).hom.braid =
      BraidGroup.cast ((len_word l).trans h).symm b := by
  induction b using BraidGroup.induction_on with
  | one =>
    intro l h
    rw [map_one, map_one]
    rfl
  | σ i =>
    intro l h
    rw [braidSteps_σ, BraidGroup.σ_eq_gen, BraidGroup.cast_gen]
    exact swapStep_hom_braid i.val l
  | mul x y hx hy =>
    intro l h
    rw [map_mul, StepFamily.mul_step, Step.comp_hom, comp_braid, hx l h, hy _ _,
      BraidGroup.cast_cast, map_mul]
  | inv x hx =>
    intro l h
    have key : ((braidSteps (of (A := A)) n x⁻¹).step l h).comp
        ((braidSteps (of (A := A)) n x).step
          ((braidSteps (of (A := A)) n x⁻¹).step l h).target
          (((braidSteps (of (A := A)) n x⁻¹).step l h).length_eq.trans h)) =
        Step.id (of (A := A)) l := by
      rw [← StepFamily.mul_step, ← map_mul, inv_mul_cancel, map_one]
      rfl
    have hb := congrArg (fun s : Step (of (A := A)) l ↦ s.hom.braid) key
    simp only [comp_braid, id_braid] at hb
    rw [hx _ _, BraidGroup.cast_cast] at hb
    exact (eq_inv_of_mul_eq_one_left hb).trans (map_inv _ x).symm

/-- The braid of the interpretation of a morphism in the colored braid category itself is the
braid of the morphism. -/
theorem interpMap_of_braid {X Y : ColoredBraid A} (f : X ⟶ Y) :
    (interpMap (of (A := A)) f).braid =
      BraidGroup.cast (congrArg len (word_toList X)).symm f.braid := by
  rw [interpMap, Step.toHom, comp_braid, eqToHom_braid, map_one, mul_one, braidSteps_hom_braid]

/-- The comparison of tensor products of words is an identity braid. -/
theorem appendIso_hom_braid : ∀ l l' : List A, (appendIso (of (A := A)) l l').hom.braid = 1
  | [], _ => rfl
  | a :: l, l' => by
    rw [appendIso_cons_hom, comp_braid, associator_hom_braid, whiskerLeft_braid,
      appendIso_hom_braid l l', BraidGroup.juxt_one, map_one, mul_one]

/-! ## The interpretation along the letters is the identity -/

/-- The interpretation of the colored braid category in itself, along the one-letter words, is
isomorphic to the identity functor: every word is the tensor product of its letters, and the
interpretation of a braid is that braid. -/
def interpOfIso : interp (of (A := A)) ≅ 𝟭 (ColoredBraid A) :=
  NatIso.ofComponents (fun X ↦ eqToIso (word_toList X)) (fun {X Y} f ↦ by
    apply hom_ext
    change (interpMap of f ≫ eqToHom (word_toList Y)).braid =
      (eqToHom (word_toList X) ≫ f).braid
    rw [comp_braid, comp_braid, eqToHom_braid, eqToHom_braid, map_one, mul_one, one_mul,
      interpMap_of_braid])

@[simp]
theorem interpOfIso_hom_app (X : ColoredBraid A) :
    (interpOfIso (A := A)).hom.app X = eqToHom (word_toList X) :=
  rfl

/-- The isomorphism of the interpretation along the letters with the identity functor is
monoidal. -/
instance interpOfIso_isMonoidal : NatTrans.IsMonoidal (interpOfIso (A := A)).hom where
  unit := by
    apply hom_ext
    simp [interpεIso]
  tensor X Y := by
    apply hom_ext
    simp [interpμIso, appendIso_hom_braid, eqToHom_braid]

end ColoredBraid

/-! ## Axiom audit -/

/-- info: 'ProjectEpisteme.ColoredBraid.interpOfIso' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms ColoredBraid.interpOfIso

/-- info: 'ProjectEpisteme.ColoredBraid.interpOfIso_isMonoidal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms ColoredBraid.interpOfIso_isMonoidal

end ProjectEpisteme
