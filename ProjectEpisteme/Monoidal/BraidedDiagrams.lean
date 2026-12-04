/-
Copyright (c) 2026 Masahiko G. Yamada. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import ProjectEpisteme.Monoidal.BraidAt
public import ProjectEpisteme.Monoidal.BraidedCoherenceExamples

/-!
# The diagrams B3–B7 of a braided monoidal category, by coherence

Library layer of the Monoidal track, phase 2D of the design and Phase 4 of the Joyal–Street
roadmap (`docs/Project_Episteme_Joyal_Street_Coherence_Roadmap.md`, §2.4).

Source: A. Joyal and R. Street, "Braided monoidal categories", Macquarie Mathematics Report
860081 (1986). Proposition 1 (§1, pp. 2–3) says that the diagrams B3–B7 commute in a braided
monoidal category, and the text after the coherence result (§4, p. 20) draws three equalities
of braids that "reprove B5, B6, B7". Ledger: `docs/ledger/js/JS86.md`, rows JS86-S1-01,
JS86-S4-R05, JS86-S4-R06 and JS86-S4-R07.

This file proves Proposition 1 in that second way, for all five diagrams. Each path of a diagram
is a formal arrow, its braid is computed as a word in the generators
(`Monoidal/BraidAt.lean`), the two words are equal in the braid group, and the coherence theorem
(`FormalArrow.interp_eq_of_coloredBraid_eq`, row JS86-S4-R03) gives the equation in every
braided monoidal category. The source proves the proposition from the hexagons B1 and B2
(p. 4).

## The diagrams

The source writes `A`, `B`, `C`, `D` for the objects, `a` for the associator, `l` and `r` for
the unitors and `c` for the braiding, and omits `⊗`. The upper path is the one that the left
picture of p. 20 draws, and the lower path the one of the right picture.

* **B3.** `c : A I ⟶ I A` followed by `l` is `r`. The crossing of the strands of `A` with no
  strand is the identity braid.
* **B4.** `c : I C ⟶ C I` followed by `r` is `l`.
  (`FormalArrow.braid_β_hom_unit_comp_ρ_hom`, in `Monoidal/BraidedCoherenceExamples.lean`.)
* **B5.** From `(A B) C` to `C (B A)`. Upper path: `c ⊗ 1`, then `c` of `B A` with `C`. Lower
  path: `a`, `1 ⊗ c`, `c` of `A` with `C B`, `a`. The braids are `σ₀ σ₁ σ₀` and `σ₁ σ₀ σ₁` of
  `B_3`, equal by the braid relation.
* **B6.** From `(A B) (C D)` to `B ((D A) C)`. Upper path: `c ⊗ 1`, `a`, `1 ⊗ a⁻¹`, `1 ⊗ c` of
  `A C` with `D`, `1 ⊗ a⁻¹`. Lower path: `1 ⊗ c`, `a⁻¹`, `a ⊗ 1`, `c ⊗ 1` of `A` with `B D`,
  `a ⊗ 1`, `a`. The braids are `σ₀ σ₂ σ₁` and `σ₂ σ₀ σ₁` of `B_4`, equal because `σ₀` and `σ₂`
  commute. This is the test of the distant commutation relation.
* **B7.** From `(A B) C` to `C (B A)`. Upper path: `a`, `1 ⊗ c`, `a⁻¹`, `c ⊗ 1`, `a`, `1 ⊗ c`.
  Lower path: `c ⊗ 1`, `a`, `1 ⊗ c`, `a⁻¹`, `c ⊗ 1`, and then the associator from `(C B) A` to
  `C (B A)`. The braids are `σ₁ σ₀ σ₁` and `σ₀ σ₁ σ₀` of `B_3`. The source draws the last arrow
  of the lower path from `(C B) A` to `C (B A)` and labels it `a⁻¹`; in that direction it is
  `a`.

mathlib has B3 as `braiding_leftUnitor`, B4 as `braiding_rightUnitor`, and B7, without its first
associator, as `BraidedCategory.yang_baxter`; three `example`s check these statements against
the ones here. B5 and B6 were not found in mathlib.

The braids are computed for formal objects with one color each, which is the case that gives
the equations for all objects of a braided monoidal category: the colors are then the objects
of the category.

## Main declarations

* `FormalArrow.b5Upper`, `b5Lower`, `b6Upper`, `b6Lower`, `b7Upper`, `b7Lower`.
* `FormalArrow.braid_b5Upper_eq_braid_b5Lower`, `braid_b6Upper_eq_braid_b6Lower`,
  `braid_b7Upper_eq_braid_b7Lower`: the three equalities of braids of p. 20.
* `braided_diagram_b3`, …, `braided_diagram_b7`, and `braided_diagrams_b3_b7`: Proposition 1.

## Size, choice and computability

The statements hold for a braided monoidal category `C : Type u₁` with morphisms in `Type v₁`,
for all `u₁` and `v₁`: they use the direction of the coherence theorem that has no restriction
on the universes. No definition is marked `noncomputable`.
-/

@[expose] public section

namespace ProjectEpisteme

open CategoryTheory MonoidalCategory BraidedCategory
open FreeMonoidalCategory (projectObj)

universe v₁ u₁ u

namespace FormalArrow

variable {A : Type u}

/-! ## B3: the crossing with the unit object on the right -/

/-- The crossing with the unit object on the right, followed by the left unitor, has the braid
of the right unitor: the crossing of the strands of `X` with no strand is the identity
braid. -/
theorem braid_β_hom_unit_right_comp_l_hom (X : FreeMonoidalCategory A) :
    ((β_hom X FreeMonoidalCategory.unit).comp (l_hom X)).braid = (ρ_hom X).braid := by
  rw [braid_comp, braid_l_hom, braid_ρ_hom, map_one, mul_one]
  exact BraidGroup.crossing_zero_right (word X).len

/-! ## B5 -/

/-- The upper path of B5, from `(X ⊗ Y) ⊗ Z` to `Z ⊗ (Y ⊗ X)`: the crossing of `X` with `Y`,
and then the crossing of `Y ⊗ X` with `Z`. -/
def b5Upper (X Y Z : FreeMonoidalCategory A) : (X.tensor Y).tensor Z ⟶ᵇ Z.tensor (Y.tensor X) :=
  ((β_hom X Y).whiskerRight Z).comp (β_hom (Y.tensor X) Z)

/-- The lower path of B5, from `(X ⊗ Y) ⊗ Z` to `Z ⊗ (Y ⊗ X)`: the crossing of `Y` with `Z`,
and then the crossing of `X` with `Z ⊗ Y`. -/
def b5Lower (X Y Z : FreeMonoidalCategory A) : (X.tensor Y).tensor Z ⟶ᵇ Z.tensor (Y.tensor X) :=
  (α_hom X Y Z).comp <| ((β_hom Y Z).whiskerLeft X).comp <|
    (β_hom X (Z.tensor Y)).comp (α_hom Z Y X)

/-- For three colors, the upper path of B5 has the braid `σ₀ σ₁ σ₀`: the left picture of B5 on
p. 20 of the source. -/
theorem braid_b5Upper (a b c : A) :
    (b5Upper (.of a) (.of b) (.of c)).braid =
      (BraidGroup.gen 0 * BraidGroup.gen 1 * BraidGroup.gen 0 : BraidGroup 3) := by
  rw [braid_eq_braidAt]
  simp only [b5Upper, braidAt_comp, braidAt_whiskerRight, braidAt_β_hom, len_word_of,
    len_word_tensor, Nat.reduceAdd, BraidGroup.cross_one_one, BraidGroup.cross_two_one,
    mul_assoc]

/-- For three colors, the lower path of B5 has the braid `σ₁ σ₀ σ₁`: the right picture of B5 on
p. 20 of the source. -/
theorem braid_b5Lower (a b c : A) :
    (b5Lower (.of a) (.of b) (.of c)).braid =
      (BraidGroup.gen 1 * BraidGroup.gen 0 * BraidGroup.gen 1 : BraidGroup 3) := by
  rw [braid_eq_braidAt]
  simp only [b5Lower, braidAt_comp, braidAt_whiskerLeft, braidAt_β_hom, braidAt_α_hom,
    len_word_of, len_word_tensor, Nat.reduceAdd, BraidGroup.cross_one_one,
    BraidGroup.cross_one_two, one_mul, mul_one, mul_assoc]

/-- `JS86-S4-R05` (Joyal–Street 1986, §4, p. 20, the equality of braids B5). For three colors,
the two paths of B5 have the same braid, by the braid relation `σ₀ σ₁ σ₀ = σ₁ σ₀ σ₁` of
`B_3`. -/
theorem braid_b5Upper_eq_braid_b5Lower (a b c : A) :
    (b5Upper (.of a) (.of b) (.of c)).braid = (b5Lower (.of a) (.of b) (.of c)).braid := by
  rw [braid_b5Upper, braid_b5Lower]
  exact BraidGroup.gen_braid (by decide)

/-! ## B6 -/

/-- The upper path of B6, from `(W ⊗ X) ⊗ (Y ⊗ Z)` to `X ⊗ ((Z ⊗ W) ⊗ Y)`: the crossing of `W`
with `X`, and then the crossing of `W ⊗ Y` with `Z`. -/
def b6Upper (W X Y Z : FreeMonoidalCategory A) :
    (W.tensor X).tensor (Y.tensor Z) ⟶ᵇ X.tensor ((Z.tensor W).tensor Y) :=
  ((β_hom W X).whiskerRight (Y.tensor Z)).comp <| (α_hom X W (Y.tensor Z)).comp <|
    ((α_inv W Y Z).whiskerLeft X).comp <| ((β_hom (W.tensor Y) Z).whiskerLeft X).comp
      ((α_inv Z W Y).whiskerLeft X)

/-- The lower path of B6, from `(W ⊗ X) ⊗ (Y ⊗ Z)` to `X ⊗ ((Z ⊗ W) ⊗ Y)`: the crossing of `Y`
with `Z`, and then the crossing of `W` with `X ⊗ Z`. -/
def b6Lower (W X Y Z : FreeMonoidalCategory A) :
    (W.tensor X).tensor (Y.tensor Z) ⟶ᵇ X.tensor ((Z.tensor W).tensor Y) :=
  ((β_hom Y Z).whiskerLeft (W.tensor X)).comp <| (α_inv (W.tensor X) Z Y).comp <|
    ((α_hom W X Z).whiskerRight Y).comp <| ((β_hom W (X.tensor Z)).whiskerRight Y).comp <|
      ((α_hom X Z W).whiskerRight Y).comp (α_hom X (Z.tensor W) Y)

/-- For four colors, the upper path of B6 has the braid `σ₀ σ₂ σ₁`: the left picture of B6 on
p. 20 of the source. -/
theorem braid_b6Upper (a b c d : A) :
    (b6Upper (.of a) (.of b) (.of c) (.of d)).braid =
      (BraidGroup.gen 0 * BraidGroup.gen 2 * BraidGroup.gen 1 : BraidGroup 4) := by
  rw [braid_eq_braidAt]
  simp only [b6Upper, braidAt_comp, braidAt_whiskerLeft, braidAt_whiskerRight, braidAt_β_hom,
    braidAt_α_hom, braidAt_α_inv, len_word_of, len_word_tensor, Nat.reduceAdd,
    BraidGroup.cross_one_one, BraidGroup.cross_two_one, one_mul, mul_one, mul_assoc]

/-- For four colors, the lower path of B6 has the braid `σ₂ σ₀ σ₁`: the right picture of B6 on
p. 20 of the source. -/
theorem braid_b6Lower (a b c d : A) :
    (b6Lower (.of a) (.of b) (.of c) (.of d)).braid =
      (BraidGroup.gen 2 * BraidGroup.gen 0 * BraidGroup.gen 1 : BraidGroup 4) := by
  rw [braid_eq_braidAt]
  simp only [b6Lower, braidAt_comp, braidAt_whiskerLeft, braidAt_whiskerRight, braidAt_β_hom,
    braidAt_α_hom, braidAt_α_inv, len_word_of, len_word_tensor, Nat.reduceAdd,
    BraidGroup.cross_one_one, BraidGroup.cross_one_two, one_mul, mul_one, mul_assoc]

/-- `JS86-S4-R06` (Joyal–Street 1986, §4, p. 20, the equality of braids B6). For four colors,
the two paths of B6 have the same braid, because the generators `σ₀` and `σ₂` of `B_4`
commute. -/
theorem braid_b6Upper_eq_braid_b6Lower (a b c d : A) :
    (b6Upper (.of a) (.of b) (.of c) (.of d)).braid =
      (b6Lower (.of a) (.of b) (.of c) (.of d)).braid := by
  rw [braid_b6Upper, braid_b6Lower, (BraidGroup.gen_comm (by decide : 0 + 1 < 2)).eq]

/-! ## B7 -/

/-- The upper path of B7, from `(X ⊗ Y) ⊗ Z` to `Z ⊗ (Y ⊗ X)`: the crossings of `Y` with `Z`,
of `X` with `Z` and of `X` with `Y`, in this order. -/
def b7Upper (X Y Z : FreeMonoidalCategory A) : (X.tensor Y).tensor Z ⟶ᵇ Z.tensor (Y.tensor X) :=
  (α_hom X Y Z).comp <| ((β_hom Y Z).whiskerLeft X).comp <| (α_inv X Z Y).comp <|
    ((β_hom X Z).whiskerRight Y).comp <| (α_hom Z X Y).comp ((β_hom X Y).whiskerLeft Z)

/-- The lower path of B7, from `(X ⊗ Y) ⊗ Z` to `Z ⊗ (Y ⊗ X)`: the crossings of `X` with `Y`,
of `X` with `Z` and of `Y` with `Z`, in this order. -/
def b7Lower (X Y Z : FreeMonoidalCategory A) : (X.tensor Y).tensor Z ⟶ᵇ Z.tensor (Y.tensor X) :=
  ((β_hom X Y).whiskerRight Z).comp <| (α_hom Y X Z).comp <| ((β_hom X Z).whiskerLeft Y).comp <|
    (α_inv Y Z X).comp <| ((β_hom Y Z).whiskerRight X).comp (α_hom Z Y X)

/-- For three colors, the upper path of B7 has the braid `σ₁ σ₀ σ₁`: the left picture of B7 on
p. 20 of the source. -/
theorem braid_b7Upper (a b c : A) :
    (b7Upper (.of a) (.of b) (.of c)).braid =
      (BraidGroup.gen 1 * BraidGroup.gen 0 * BraidGroup.gen 1 : BraidGroup 3) := by
  rw [braid_eq_braidAt]
  simp only [b7Upper, braidAt_comp, braidAt_whiskerLeft, braidAt_whiskerRight, braidAt_β_hom,
    braidAt_α_hom, braidAt_α_inv, len_word_of, len_word_tensor, Nat.reduceAdd,
    BraidGroup.cross_one_one, one_mul, mul_assoc]

/-- For three colors, the lower path of B7 has the braid `σ₀ σ₁ σ₀`: the right picture of B7 on
p. 20 of the source. -/
theorem braid_b7Lower (a b c : A) :
    (b7Lower (.of a) (.of b) (.of c)).braid =
      (BraidGroup.gen 0 * BraidGroup.gen 1 * BraidGroup.gen 0 : BraidGroup 3) := by
  rw [braid_eq_braidAt]
  simp only [b7Lower, braidAt_comp, braidAt_whiskerLeft, braidAt_whiskerRight, braidAt_β_hom,
    braidAt_α_hom, braidAt_α_inv, len_word_of, len_word_tensor, Nat.reduceAdd,
    BraidGroup.cross_one_one, one_mul, mul_one, mul_assoc]

/-- `JS86-S4-R07` (Joyal–Street 1986, §4, p. 20, the equality of braids B7). For three colors,
the two paths of B7 have the same braid, by the braid relation `σ₁ σ₀ σ₁ = σ₀ σ₁ σ₀` of
`B_3`. -/
theorem braid_b7Upper_eq_braid_b7Lower (a b c : A) :
    (b7Upper (.of a) (.of b) (.of c)).braid = (b7Lower (.of a) (.of b) (.of c)).braid := by
  rw [braid_b7Upper, braid_b7Lower]
  exact (BraidGroup.gen_braid (by decide)).symm

/-! ## The interpretations -/

section Soundness

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C] [BraidedCategory C]

/-- The two paths of B5 for three colors have the same interpretation in every braided monoidal
category. -/
theorem interp_b5Upper_eq_interp_b5Lower (F : A → C) (a b c : A) :
    (b5Upper (.of a) (.of b) (.of c)).interp F = (b5Lower (.of a) (.of b) (.of c)).interp F :=
  interp_eq_of_coloredBraid_eq
    (coloredBraid_eq_iff_braid_eq.mpr (braid_b5Upper_eq_braid_b5Lower a b c)) F

/-- The two paths of B6 for four colors have the same interpretation in every braided monoidal
category. -/
theorem interp_b6Upper_eq_interp_b6Lower (F : A → C) (a b c d : A) :
    (b6Upper (.of a) (.of b) (.of c) (.of d)).interp F =
      (b6Lower (.of a) (.of b) (.of c) (.of d)).interp F :=
  interp_eq_of_coloredBraid_eq
    (coloredBraid_eq_iff_braid_eq.mpr (braid_b6Upper_eq_braid_b6Lower a b c d)) F

/-- The two paths of B7 for three colors have the same interpretation in every braided monoidal
category. -/
theorem interp_b7Upper_eq_interp_b7Lower (F : A → C) (a b c : A) :
    (b7Upper (.of a) (.of b) (.of c)).interp F = (b7Lower (.of a) (.of b) (.of c)).interp F :=
  interp_eq_of_coloredBraid_eq
    (coloredBraid_eq_iff_braid_eq.mpr (braid_b7Upper_eq_braid_b7Lower a b c)) F

end Soundness

end FormalArrow

/-! ## Proposition 1 -/

section Proposition

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C] [BraidedCategory C]

/-- The diagram B3 of a braided monoidal category: the braiding with the unit object on the
right, followed by the left unitor, is the right unitor. It is mathlib's `braiding_leftUnitor`,
proved here from the coherence theorem. -/
theorem braided_diagram_b3 (X : C) : (β_ X (𝟙_ C)).hom ≫ (λ_ X).hom = (ρ_ X).hom :=
  FormalArrow.interp_eq_of_coloredBraid_eq (A := C)
    (FormalArrow.coloredBraid_eq_iff_braid_eq.mpr
      (FormalArrow.braid_β_hom_unit_right_comp_l_hom (.of X))) fun X ↦ X

/-- The diagram B4 of a braided monoidal category: the braiding with the unit object on the
left, followed by the right unitor, is the left unitor. It is mathlib's `braiding_rightUnitor`,
proved here from the coherence theorem. -/
theorem braided_diagram_b4 (X : C) : (β_ (𝟙_ C) X).hom ≫ (ρ_ X).hom = (λ_ X).hom :=
  FormalArrow.interp_eq_of_coloredBraid_eq (A := C)
    (FormalArrow.coloredBraid_eq_iff_braid_eq.mpr
      (FormalArrow.braid_β_hom_unit_comp_ρ_hom (.of X))) fun X ↦ X

/-- The diagram B5 of a braided monoidal category, from `(X ⊗ Y) ⊗ Z` to `Z ⊗ (Y ⊗ X)`: the
braiding of `X` with `Y` followed by the braiding of `Y ⊗ X` with `Z` is the braiding of `Y`
with `Z` followed by the braiding of `X` with `Z ⊗ Y`, up to associators. -/
theorem braided_diagram_b5 (X Y Z : C) :
    (β_ X Y).hom ▷ Z ≫ (β_ (Y ⊗ X) Z).hom =
      (α_ X Y Z).hom ≫ X ◁ (β_ Y Z).hom ≫ (β_ X (Z ⊗ Y)).hom ≫ (α_ Z Y X).hom :=
  FormalArrow.interp_b5Upper_eq_interp_b5Lower (A := C) (fun X ↦ X) X Y Z

/-- The diagram B6 of a braided monoidal category, from `(W ⊗ X) ⊗ (Y ⊗ Z)` to
`X ⊗ ((Z ⊗ W) ⊗ Y)`: the braiding of `W` with `X` and the braiding of `Y` with `Z` commute, in
the form with the braidings of `W ⊗ Y` with `Z` and of `W` with `X ⊗ Z`. -/
theorem braided_diagram_b6 (W X Y Z : C) :
    (β_ W X).hom ▷ (Y ⊗ Z) ≫ (α_ X W (Y ⊗ Z)).hom ≫ X ◁ (α_ W Y Z).inv ≫
        X ◁ (β_ (W ⊗ Y) Z).hom ≫ X ◁ (α_ Z W Y).inv =
      (W ⊗ X) ◁ (β_ Y Z).hom ≫ (α_ (W ⊗ X) Z Y).inv ≫ (α_ W X Z).hom ▷ Y ≫
        (β_ W (X ⊗ Z)).hom ▷ Y ≫ (α_ X Z W).hom ▷ Y ≫ (α_ X (Z ⊗ W) Y).hom :=
  FormalArrow.interp_b6Upper_eq_interp_b6Lower (A := C) (fun X ↦ X) W X Y Z

/-- The diagram B7 of a braided monoidal category, from `(X ⊗ Y) ⊗ Z` to `Z ⊗ (Y ⊗ X)`: the
Yang–Baxter equation. The braidings of `Y` with `Z`, of `X` with `Z` and of `X` with `Y`, in
this order, give the same morphism as the braidings of `X` with `Y`, of `X` with `Z` and of `Y`
with `Z`. -/
theorem braided_diagram_b7 (X Y Z : C) :
    (α_ X Y Z).hom ≫ X ◁ (β_ Y Z).hom ≫ (α_ X Z Y).inv ≫ (β_ X Z).hom ▷ Y ≫
        (α_ Z X Y).hom ≫ Z ◁ (β_ X Y).hom =
      (β_ X Y).hom ▷ Z ≫ (α_ Y X Z).hom ≫ Y ◁ (β_ X Z).hom ≫ (α_ Y Z X).inv ≫
        (β_ Y Z).hom ▷ X ≫ (α_ Z Y X).hom :=
  FormalArrow.interp_b7Upper_eq_interp_b7Lower (A := C) (fun X ↦ X) X Y Z

/-- B3 has the statement of mathlib's `braiding_leftUnitor`. -/
example (X : C) : (β_ X (𝟙_ C)).hom ≫ (λ_ X).hom = (ρ_ X).hom :=
  braiding_leftUnitor X

/-- B4 has the statement of mathlib's `braiding_rightUnitor`. -/
example (X : C) : (β_ (𝟙_ C) X).hom ≫ (ρ_ X).hom = (λ_ X).hom :=
  braiding_rightUnitor X

/-- B7 is mathlib's `BraidedCategory.yang_baxter`, which starts at `X ⊗ (Y ⊗ Z)`, composed with
the associator of `X`, `Y` and `Z`. -/
example (X Y Z : C) :
    (α_ X Y Z).hom ≫ X ◁ (β_ Y Z).hom ≫ (α_ X Z Y).inv ≫ (β_ X Z).hom ▷ Y ≫
        (α_ Z X Y).hom ≫ Z ◁ (β_ X Y).hom =
      (β_ X Y).hom ▷ Z ≫ (α_ Y X Z).hom ≫ Y ◁ (β_ X Z).hom ≫ (α_ Y Z X).inv ≫
        (β_ Y Z).hom ▷ X ≫ (α_ Z Y X).hom := by
  rw [← yang_baxter X Y Z, Iso.hom_inv_id_assoc]

/-- `JS86-S1-01` (Joyal–Street 1986, §1, Proposition 1, pp. 2–3). In a braided monoidal
category the diagrams B3, B4, B5, B6 and B7 commute. The objects `W`, `X`, `Y`, `Z` are the
source's `A`, `B`, `C`, `D`. -/
theorem braided_diagrams_b3_b7 (W X Y Z : C) :
    ((β_ W (𝟙_ C)).hom ≫ (λ_ W).hom = (ρ_ W).hom) ∧
    ((β_ (𝟙_ C) Y).hom ≫ (ρ_ Y).hom = (λ_ Y).hom) ∧
    ((β_ W X).hom ▷ Y ≫ (β_ (X ⊗ W) Y).hom =
      (α_ W X Y).hom ≫ W ◁ (β_ X Y).hom ≫ (β_ W (Y ⊗ X)).hom ≫ (α_ Y X W).hom) ∧
    ((β_ W X).hom ▷ (Y ⊗ Z) ≫ (α_ X W (Y ⊗ Z)).hom ≫ X ◁ (α_ W Y Z).inv ≫
        X ◁ (β_ (W ⊗ Y) Z).hom ≫ X ◁ (α_ Z W Y).inv =
      (W ⊗ X) ◁ (β_ Y Z).hom ≫ (α_ (W ⊗ X) Z Y).inv ≫ (α_ W X Z).hom ▷ Y ≫
        (β_ W (X ⊗ Z)).hom ▷ Y ≫ (α_ X Z W).hom ▷ Y ≫ (α_ X (Z ⊗ W) Y).hom) ∧
    ((α_ W X Y).hom ≫ W ◁ (β_ X Y).hom ≫ (α_ W Y X).inv ≫ (β_ W Y).hom ▷ X ≫
        (α_ Y W X).hom ≫ Y ◁ (β_ W X).hom =
      (β_ W X).hom ▷ Y ≫ (α_ X W Y).hom ≫ X ◁ (β_ W Y).hom ≫ (α_ X Y W).inv ≫
        (β_ X Y).hom ▷ W ≫ (α_ Y X W).hom) :=
  ⟨braided_diagram_b3 W, braided_diagram_b4 Y, braided_diagram_b5 W X Y,
    braided_diagram_b6 W X Y Z, braided_diagram_b7 W X Y⟩

end Proposition

/-! ## Axiom audit -/

/-- info: 'ProjectEpisteme.FormalArrow.braid_eq_braidAt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms FormalArrow.braid_eq_braidAt

/-- info: 'ProjectEpisteme.FormalArrow.braid_b6Upper_eq_braid_b6Lower' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms FormalArrow.braid_b6Upper_eq_braid_b6Lower

/-- info: 'ProjectEpisteme.braided_diagrams_b3_b7' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms braided_diagrams_b3_b7

end ProjectEpisteme
