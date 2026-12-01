/-
Copyright (c) 2026 Masahiko G. Yamada. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import ProjectEpisteme.Monoidal.InterpretationMonoidal

/-!
# The interpretation of colored braids is a braided functor

Library layer of the Monoidal track, phase 2D of the design and Phase 3 of the Joyal–Street
roadmap (`docs/Project_Episteme_Joyal_Street_Coherence_Roadmap.md`, §2.2 and §2.3).

Source: A. Joyal and R. Street, "Braided monoidal categories", Macquarie Mathematics Report
860081 (1986), §4, proof of Theorem 4, p. 18. The source says that properties B1 and B2 in the
braid category, and the fact that `n = 1 + ⋯ + 1`, show that each `c_{m,n}` is built up from
`c_{1,1} = τ_1` using the monoidal structure, so that `c_{A,A} = φ(τ_1)` implies that `φ` is
braided. Ledger: `docs/ledger/js/JS86.md`, row JS86-S4-04, which stays unreviewed.

For a braided monoidal category `C` and a family `F : A → C`, this file proves that
`ColoredBraid.interp F` is a braided strong monoidal functor (`ColoredBraid.interpBraided`).

## Construction

The block crossing `crossing m n = cross 0 m n` is built in `Braid/Crossing.lean` by two
recursions, and each matches a hexagon of `C`.

* `row s (n + 1) = gen s * row (s + 1) n` passes one strand across `n`. `rowHom F a l₂ rest` is
  the braiding of `F a` with the tensor product of `l₂`, inside the tensor product of
  `a :: (l₂ ++ rest)`. Its recursion `rowHom_cons` is the hexagon for a tensor product on the
  right, `BraidedCategory.braiding_tensor_right_hom`. `braidSteps_row_step` identifies the steps
  of `row 0 n` with it.
* `cross s (m + 1) n = cross (s + 1) m n * row s n` passes `m + 1` strands across `n`.
  `crossHom F l₁ l₂` is the braiding of the tensor products of `l₁` and `l₂`, conjugated by
  `appendIso`. Its recursion `crossHom_cons` is the hexagon for a tensor product on the left,
  `BraidedCategory.braiding_tensor_left_hom`. `braidSteps_cross_step` identifies the steps of
  `cross 0 m n` with it.
* In both inductions the tail of the product is a braid placed after the first strand,
  `shift 1`, by `BraidGroup.shift_row` and `BraidGroup.shift_cross`, and
  `braidSteps_shift_one_step` computes its steps.

## Main declarations

* `BraidInterpretation.rowHom`, `BraidInterpretation.crossHom`, with `rowHom_cons` and
  `crossHom_cons`.
* `BraidInterpretation.braidSteps_row_step`, `BraidInterpretation.braidSteps_cross_step`.
* `ColoredBraid.interpMap_braiding`, `ColoredBraid.interpBraided`.

## Size, choice and computability

As in `Interpretation.lean`. No definition is marked `noncomputable`.
-/

@[expose] public section

namespace ProjectEpisteme

open CategoryTheory MonoidalCategory BraidedCategory

universe v₁ u₁ u

namespace BraidInterpretation

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C] [BraidedCategory C]
  {A : Type u} (F : A → C)

/-! ## The braiding of one factor with a block, and of a block with a block -/

/-- The factor `F a` passes across the tensor product of `l₂`, inside the tensor product of
`a :: (l₂ ++ rest)`. -/
def rowHom (a : A) (l₂ rest : List A) :
    tensorList F (a :: (l₂ ++ rest)) ⟶ tensorList F (l₂ ++ a :: rest) :=
  F a ◁ (appendIso F l₂ rest).inv ≫ (α_ (F a) (tensorList F l₂) (tensorList F rest)).inv ≫
    (β_ (F a) (tensorList F l₂)).hom ▷ tensorList F rest ≫
      (α_ (tensorList F l₂) (F a) (tensorList F rest)).hom ≫ (appendIso F l₂ (a :: rest)).hom

/-- The tensor product of `l₁` passes across the tensor product of `l₂`. -/
def crossHom (l₁ l₂ : List A) : tensorList F (l₁ ++ l₂) ⟶ tensorList F (l₂ ++ l₁) :=
  (appendIso F l₁ l₂).inv ≫ (β_ (tensorList F l₁) (tensorList F l₂)).hom ≫
    (appendIso F l₂ l₁).hom

theorem rowHom_nil (a : A) (rest : List A) : rowHom F a [] rest = 𝟙 _ := by
  simp only [rowHom, List.nil_append, appendIso_nil_inv, appendIso_nil_hom,
    braiding_tensorUnit_right]
  monoidal

/-- The recursion for `rowHom`: the hexagon for a tensor product on the right. -/
theorem rowHom_cons (a b : A) (l₂ rest : List A) :
    swapHom (F a) (F b) (tensorList F (l₂ ++ rest)) ≫ F b ◁ rowHom F a l₂ rest =
      rowHom F a (b :: l₂) rest := by
  simp only [rowHom, List.cons_append, appendIso_cons_inv, appendIso_cons_hom,
    MonoidalCategory.whiskerLeft_comp, Category.assoc]
  rw [swapHom_naturality_assoc]
  simp only [swapHom, braiding_tensor_right_hom]
  monoidal

theorem crossHom_nil (l₂ : List A) :
    crossHom F [] l₂ = eqToHom (congrArg (tensorList F) (List.append_nil l₂).symm) := by
  rw [← cancel_mono (eqToHom (congrArg (tensorList F) (List.append_nil l₂)))]
  simp only [crossHom, List.nil_append, appendIso_nil_inv, braiding_tensorUnit_left,
    Category.assoc, appendIso_nil_right_hom, eqToHom_trans, eqToHom_refl]
  monoidal

/-- The recursion for `crossHom`: the hexagon for a tensor product on the left. -/
theorem crossHom_cons (a : A) (l₁ l₂ : List A) :
    F a ◁ crossHom F l₁ l₂ ≫ rowHom F a l₂ l₁ = crossHom F (a :: l₁) l₂ := by
  simp only [crossHom, rowHom, List.cons_append, appendIso_cons_inv,
    braiding_tensor_left_hom, MonoidalCategory.whiskerLeft_comp, Category.assoc,
    whiskerLeft_hom_inv_assoc]
  monoidal

/-! ## The steps of the crossings -/

omit [BraidedCategory C] in
/-- Steps whose targets are equal and whose morphisms agree up to the identification of the
targets are equal. -/
theorem Step.ext_eqToHom {l : List A} {s t : Step F l} (h : s.target = t.target)
    (h' : s.hom ≫ eqToHom (congrArg (tensorList F) h) = t.hom) : s = t := by
  obtain ⟨st, sl, sh⟩ := s
  obtain ⟨tt, tl, th⟩ := t
  obtain rfl : st = tt := h
  obtain rfl : sh = th := by simpa using h'
  rfl

/-- The steps of a generator in range are the braiding steps. -/
theorem braidSteps_gen_step {N i : ℕ} (hi : i + 1 < N) (l : List A) (h : l.length = N) :
    (braidSteps F N (BraidGroup.gen i)).step l h = swapStep F i l := by
  rw [BraidGroup.gen_of_lt hi, braidSteps_σ]

/-- The steps of a braid placed after the first strand: on a list `a :: l`, they are the steps
of the braid on `l`, with `a` left in place. -/
theorem braidSteps_shift_one_step {k N : ℕ} (b : BraidGroup k) (a : A) (l : List A)
    (hN : 1 + k ≤ N) (hl : l.length = k) (h : (a :: l).length = N) :
    (braidSteps F N (BraidGroup.shift 1 hN b)).step (a :: l) h =
      ((braidSteps F k b).step l hl).cons a := by
  have key := braidSteps_shift_step F b [a] l hN hl h
  rw [Step.appendLeft_cons, Step.appendLeft_nil] at key
  exact key

/-- The step of `rowHom`. -/
abbrev rowStep (a : A) (l₂ rest : List A) : Step F (a :: (l₂ ++ rest)) :=
  ⟨l₂ ++ a :: rest, by simp only [List.length_append, List.length_cons]; omega,
    rowHom F a l₂ rest⟩

/-- The step of `crossHom`. -/
abbrev crossStep (l₁ l₂ : List A) : Step F (l₁ ++ l₂) :=
  ⟨l₂ ++ l₁, by simp only [List.length_append]; omega, crossHom F l₁ l₂⟩

/-- The steps of `row 0 n`, which passes the first strand across the next `n`: on the list
`a :: (l₂ ++ rest)` with `l₂` of length `n`, the factor `F a` passes across the tensor product
of `l₂`. -/
theorem braidSteps_row_step (a : A) : ∀ (l₂ rest : List A) {N : ℕ}
    (h : (a :: (l₂ ++ rest)).length = N),
    (braidSteps F N (BraidGroup.row 0 l₂.length)).step (a :: (l₂ ++ rest)) h =
      rowStep F a l₂ rest
  | [], rest, N, h => by
    rw [show (BraidGroup.row 0 ([] : List A).length : BraidGroup N) = 1 from rfl, map_one]
    exact Step.ext_heq rfl (heq_of_eq (rowHom_nil F a rest).symm)
  | b :: l₂, rest, N, h => by
    subst h
    have ih := braidSteps_row_step a l₂ rest (N := (a :: (l₂ ++ rest)).length) rfl
    have hN : 1 + (a :: (l₂ ++ rest)).length ≤ (a :: (b :: l₂ ++ rest)).length := by
      simp only [List.length_cons, List.length_append]
      omega
    have e₁ : (BraidGroup.row 0 (b :: l₂).length :
        BraidGroup (a :: (b :: l₂ ++ rest)).length) =
        BraidGroup.gen 0 * BraidGroup.shift 1 hN (BraidGroup.row 0 l₂.length) := by
      rw [BraidGroup.shift_row 1 hN (by
        simp only [List.length_cons, List.length_append]
        omega)]
      rfl
    have h₁ : (braidSteps F (a :: (b :: l₂ ++ rest)).length
        (BraidGroup.shift 1 hN (BraidGroup.row 0 l₂.length))).step
          (b :: a :: (l₂ ++ rest)) rfl = (rowStep F a l₂ rest).cons b :=
      (braidSteps_shift_one_step F _ b (a :: (l₂ ++ rest)) hN rfl _).trans
        (congrArg (Step.cons b) ih)
    have h₂ : (swapStep F 0 (a :: b :: (l₂ ++ rest))).comp ((rowStep F a l₂ rest).cons b) =
        rowStep F a (b :: l₂) rest :=
      Step.ext_heq rfl (heq_of_eq (rowHom_cons F a b l₂ rest))
    rw [e₁, map_mul, StepFamily.mul_step, braidSteps_gen_step F (by
      simp only [List.cons_append, List.length_cons, List.length_append]
      omega)]
    exact (congrArg (Step.comp _) h₁).trans h₂

/-- The steps of `cross 0 m n`, the block crossing: on the list `l₁ ++ l₂` with `l₁` of length
`m` and `l₂` of length `n`, the tensor product of `l₁` passes across that of `l₂`. -/
theorem braidSteps_cross_step : ∀ (l₁ l₂ : List A) {N : ℕ} (h : (l₁ ++ l₂).length = N),
    (braidSteps F N (BraidGroup.cross 0 l₁.length l₂.length)).step (l₁ ++ l₂) h =
      crossStep F l₁ l₂
  | [], l₂, N, h => by
    rw [show (BraidGroup.cross 0 ([] : List A).length l₂.length : BraidGroup N) = 1 from rfl,
      map_one]
    exact Step.ext_eqToHom F (List.append_nil l₂).symm
      (show 𝟙 _ ≫ eqToHom _ = crossHom F [] l₂ by rw [crossHom_nil, Category.id_comp])
  | a :: l₁, l₂, N, h => by
    subst h
    have ih := braidSteps_cross_step l₁ l₂ (N := (l₁ ++ l₂).length) rfl
    have hN : 1 + (l₁ ++ l₂).length ≤ (a :: l₁ ++ l₂).length := by
      simp only [List.cons_append, List.length_cons, List.length_append]
      omega
    have e₁ : (BraidGroup.cross 0 (a :: l₁).length l₂.length :
        BraidGroup (a :: l₁ ++ l₂).length) =
        BraidGroup.shift 1 hN (BraidGroup.cross 0 l₁.length l₂.length) *
          BraidGroup.row 0 l₂.length := by
      rw [BraidGroup.shift_cross 1 hN (by
        simp only [List.length_append]
        omega)]
      rfl
    have hS : (braidSteps F (a :: l₁ ++ l₂).length
        (BraidGroup.shift 1 hN (BraidGroup.cross 0 l₁.length l₂.length))).step
          (a :: l₁ ++ l₂) rfl = (crossStep F l₁ l₂).cons a :=
      (braidSteps_shift_one_step F _ a (l₁ ++ l₂) hN rfl _).trans (congrArg (Step.cons a) ih)
    rw [e₁, map_mul, StepFamily.mul_step, hS]
    exact (congrArg (Step.comp _) (braidSteps_row_step F a l₂ l₁ _)).trans
      (Step.ext_heq rfl (heq_of_eq (crossHom_cons F a l₁ l₂)))

/-- The morphism of the block crossing, on a list equal to a concatenation: the braiding of the
tensor products of the two blocks. -/
theorem toHom_crossing {m n : ℕ} {l₁ l₂ L L' : List A} (h₁ : l₁.length = m)
    (h₂ : l₂.length = n) (eL : L = l₁ ++ l₂) (eL' : l₂ ++ l₁ = L') (hL : L.length = m + n)
    (hT : ((braidSteps F (m + n) (BraidGroup.crossing m n)).step L hL).target = L') :
    ((braidSteps F (m + n) (BraidGroup.crossing m n)).step L hL).toHom hT =
      eqToHom (congrArg (tensorList F) eL) ≫ crossHom F l₁ l₂ ≫
        eqToHom (congrArg (tensorList F) eL') := by
  subst eL eL' h₁ h₂
  have e : (braidSteps F (l₁.length + l₂.length)
      (BraidGroup.crossing l₁.length l₂.length)).step (l₁ ++ l₂) hL = crossStep F l₁ l₂ :=
    braidSteps_cross_step F l₁ l₂ hL
  rw [Step.toHom_congr e]
  simp [Step.toHom]

end BraidInterpretation

/-! ## The interpretation is a braided functor -/

namespace ColoredBraid

open BraidInterpretation

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C] [BraidedCategory C]
  {A : Type u} (F : A → C)

/-- The interpretation of the braiding of two words is the braiding of their tensor products,
between the tensor products of the two concatenations. -/
theorem interpMap_braiding (X Y : ColoredBraid A) :
    interpMap F (β_ X Y).hom =
      eqToHom (congrArg (tensorList F) (toList_tensorObj X Y)) ≫
        crossHom F X.toList Y.toList ≫
          eqToHom (congrArg (tensorList F) (toList_tensorObj Y X).symm) :=
  toHom_crossing F X.length_toList Y.length_toList (toList_tensorObj X Y)
    (toList_tensorObj Y X).symm (X ⊗ Y).length_toList
    (braidSteps_target_toList F (β_ X Y).hom)

/-- The interpretation of the colored braid category in a braided monoidal category is a
braided strong monoidal functor. -/
instance interpBraided : (interp F).Braided where
  braided X Y := by
    rw [interp_map, interpMap_braiding]
    simp [interpμIso, crossHom]

end ColoredBraid

/-! ## Axiom audit -/

/-- info: 'ProjectEpisteme.ColoredBraid.interpBraided' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms ColoredBraid.interpBraided

end ProjectEpisteme
