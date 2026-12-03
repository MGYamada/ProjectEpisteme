/-
Copyright (c) 2026 Masahiko G. Yamada. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import ProjectEpisteme.Monoidal.BraidedCoherence

/-!
# Examples of coherence for braided monoidal categories

Library layer of the Monoidal track, phase 2D of the design and Phase 4 of the Joyal–Street
roadmap (`docs/Project_Episteme_Joyal_Street_Coherence_Roadmap.md`, §2.4).

Each example applies the coherence theorem of `Monoidal/BraidedCoherence.lean` to formal arrows
whose braids are computed in a braid group. Equal braids give an equation that holds in every
braided monoidal category (soundness), and different braids give an equation that fails in some
braided monoidal category (completeness).

## Examples

* **Rebracketing.** A formal arrow without braidings has the identity braid (`braid_ofHom`), so
  two parallel formal arrows built from associators and unitors have the same interpretation in
  every braided monoidal category (`interp_ofHom_eq_interp_ofHom`). The pentagon is a case.
* **No strand or one strand.** The braid groups `B_0` and `B_1` are trivial, so two parallel
  formal arrows out of a formal object with at most one color have the same interpretation
  (`interp_eq_of_len_word_le_one`). The crossing with the unit object is a case for every
  formal object, because the crossing with no strand is the identity braid
  (`braid_β_hom_unit_comp_ρ_hom`).
* **Inverse crossings cancel.** `crossing m n * (crossing m n)⁻¹ = 1`
  (`braid_β_hom_comp_β_inv`).
* **The braid relation.** For three colors, the two sides of the Yang–Baxter equation have the
  braids `σ₀ σ₁ σ₀` and `σ₁ σ₀ σ₁` of `B_3` (`braid_yangBaxterLeft`, `braid_yangBaxterRight`),
  which are equal by Artin's relation. So the Yang–Baxter equation holds in every braided
  monoidal category (`interp_yangBaxterLeft_eq_interp_yangBaxterRight`, and the `example` after
  it, which states the equation without formal arrows).
* **Two strands: the braiding is not a symmetry.** The double braiding of two colors has the
  braid `σ₀ σ₀ ≠ 1`, so the double braiding is not the identity in every braided monoidal
  category (`not_forall_braiding_comp_braiding_eq_id`).
* **Two strands of the same color.** The braiding of a color with itself is an endomorphism of
  `a ⊗ a` with the braid `σ₀ ≠ 1`, so the braiding of an object with itself is not the identity
  in every braided monoidal category (`not_forall_braiding_self_eq_id`). The invariant is the
  braid on the positions, and the colors of the source and the target do not determine it.

## Size, choice and computability

As in `Monoidal/BraidedCoherence.lean`. The two statements that an equation fails quantify over
the braided monoidal categories `C : Type u₁` with morphisms in `Type v₁`, for all `u₁` and
`v₁`. No definition is marked `noncomputable`.
-/

@[expose] public section

namespace ProjectEpisteme

open CategoryTheory MonoidalCategory BraidedCategory
open FreeMonoidalCategory (projectObj)

universe v₁ u₁ u

namespace FormalArrow

variable {A : Type u}

/-! ## Rebracketing -/

/-- A formal arrow without braidings has the identity braid. -/
theorem braid_ofHom {X Y : FreeMonoidalCategory A} (f : FreeMonoidalCategory.Hom X Y) :
    (ofHom f).braid = 1 := by
  induction f with
  | comp f g hf hg =>
    change (ofHom f).braid * BraidGroup.cast _ (ofHom g).braid = 1
    rw [hf, hg, map_one, mul_one]
  | whiskerLeft X f hf =>
    change BraidGroup.juxt (1 : BraidGroup (word X).len) (ofHom f).braid = 1
    rw [hf, BraidGroup.juxt_one]
  | whiskerRight f Y hf =>
    change BraidGroup.juxt (ofHom f).braid (1 : BraidGroup (word Y).len) = 1
    rw [hf, BraidGroup.juxt_one]
  | tensor f g hf hg =>
    change BraidGroup.juxt (ofHom f).braid (ofHom g).braid = 1
    rw [hf, hg, BraidGroup.juxt_one]
  | _ => rfl

section Soundness

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C] [BraidedCategory C]

/-- Two parallel formal arrows built from associators and unitors have the same interpretation
in every braided monoidal category. -/
theorem interp_ofHom_eq_interp_ofHom {X Y : FreeMonoidalCategory A}
    (f g : FreeMonoidalCategory.Hom X Y) (F : A → C) :
    (ofHom f).interp F = (ofHom g).interp F :=
  interp_eq_of_coloredBraid_eq
    (coloredBraid_eq_iff_braid_eq.mpr ((braid_ofHom f).trans (braid_ofHom g).symm)) F

/-- The pentagon, from the coherence theorem. -/
example (W X Y Z : C) :
    (α_ W X Y).hom ▷ Z ≫ (α_ W (X ⊗ Y) Z).hom ≫ W ◁ (α_ X Y Z).hom =
      (α_ (W ⊗ X) Y Z).hom ≫ (α_ W X (Y ⊗ Z)).hom :=
  interp_ofHom_eq_interp_ofHom (A := C)
    (((FreeMonoidalCategory.Hom.α_hom (.of W) (.of X) (.of Y)).whiskerRight (.of Z)).comp
      ((FreeMonoidalCategory.Hom.α_hom (.of W) ((FreeMonoidalCategory.of X).tensor (.of Y))
        (.of Z)).comp
        ((FreeMonoidalCategory.Hom.α_hom (.of X) (.of Y) (.of Z)).whiskerLeft (.of W))))
    ((FreeMonoidalCategory.Hom.α_hom ((FreeMonoidalCategory.of W).tensor (.of X)) (.of Y)
      (.of Z)).comp
      (FreeMonoidalCategory.Hom.α_hom (.of W) (.of X)
        ((FreeMonoidalCategory.of Y).tensor (.of Z))))
    fun X ↦ X

/-! ## No strand or one strand -/

/-- Two parallel formal arrows out of a formal object with at most one color have the same
interpretation in every braided monoidal category: the braid groups on no strand and on one
strand are trivial. -/
theorem interp_eq_of_len_word_le_one {X Y : FreeMonoidalCategory A} (h : (word X).len ≤ 1)
    (f g : X ⟶ᵇ Y) (F : A → C) : f.interp F = g.interp F :=
  have := BraidGroup.subsingleton_of_le_one h
  interp_eq_of_coloredBraid_eq (coloredBraid_eq_iff_braid_eq.mpr (Subsingleton.elim _ _)) F

end Soundness

/-- The crossing with the unit object, followed by the right unitor, has the braid of the left
unitor: the crossing of no strand with the strands of `X` is the identity braid. -/
theorem braid_β_hom_unit_comp_ρ_hom (X : FreeMonoidalCategory A) :
    ((β_hom FreeMonoidalCategory.unit X).comp (ρ_hom X)).braid = (l_hom X).braid := by
  rw [braid_comp, braid_ρ_hom, braid_l_hom, map_one, mul_one]
  exact BraidGroup.crossing_zero_left (word X).len

/-- The braiding with the unit object, from the coherence theorem. -/
example {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C] [BraidedCategory C] (X : C) :
    (β_ (𝟙_ C) X).hom ≫ (ρ_ X).hom = (λ_ X).hom :=
  interp_eq_of_coloredBraid_eq (A := C)
    (coloredBraid_eq_iff_braid_eq.mpr (braid_β_hom_unit_comp_ρ_hom (.of X))) fun X ↦ X

/-! ## Inverse crossings cancel -/

/-- A crossing followed by its inverse has the identity braid. -/
theorem braid_β_hom_comp_β_inv (X Y : FreeMonoidalCategory A) :
    ((β_hom X Y).comp (β_inv X Y)).braid = (FormalArrow.id (X.tensor Y)).braid := by
  change BraidGroup.crossing (word X).len (word Y).len *
    BraidGroup.cast (Nat.add_comm (word X).len (word Y).len).symm
      (BraidGroup.cast (Nat.add_comm (word X).len (word Y).len)
        (BraidGroup.crossing (word X).len (word Y).len)⁻¹) = 1
  rw [BraidGroup.cast_cast, BraidGroup.cast_rfl, mul_inv_cancel]

/-! ## The braid relation -/

/-- The left side of the Yang–Baxter equation for three formal objects: the crossings of
`X` with `Y`, of `X` with `Z` and of `Y` with `Z`, in this order. -/
def yangBaxterLeft (X Y Z : FreeMonoidalCategory A) :
    X.tensor (Y.tensor Z) ⟶ᵇ Z.tensor (Y.tensor X) :=
  (α_inv X Y Z).comp <| ((β_hom X Y).whiskerRight Z).comp <| (α_hom Y X Z).comp <|
    ((β_hom X Z).whiskerLeft Y).comp <| (α_inv Y Z X).comp <|
      ((β_hom Y Z).whiskerRight X).comp (α_hom Z Y X)

/-- The right side of the Yang–Baxter equation for three formal objects: the crossings of
`Y` with `Z`, of `X` with `Z` and of `X` with `Y`, in this order. -/
def yangBaxterRight (X Y Z : FreeMonoidalCategory A) :
    X.tensor (Y.tensor Z) ⟶ᵇ Z.tensor (Y.tensor X) :=
  ((β_hom Y Z).whiskerLeft X).comp <| (α_inv X Z Y).comp <| ((β_hom X Z).whiskerRight Y).comp <|
    (α_hom Z X Y).comp ((β_hom X Y).whiskerLeft Z)

/-- A crossing of the first two of three strands is the first generator of `B_3`. -/
theorem juxt_crossing_one_one_one :
    BraidGroup.juxt (BraidGroup.crossing 1 1) (1 : BraidGroup 1) =
      (BraidGroup.gen 0 : BraidGroup 3) := by
  rw [BraidGroup.juxt_one_right, BraidGroup.crossing_one_one]
  exact BraidGroup.shift_gen (k := 2) 0 _ (i := 0) (by decide)

/-- A crossing of the last two of three strands is the second generator of `B_3`. -/
theorem juxt_one_crossing_one_one :
    BraidGroup.juxt (1 : BraidGroup 1) (BraidGroup.crossing 1 1) =
      (BraidGroup.gen 1 : BraidGroup 3) := by
  rw [BraidGroup.juxt_one_left, BraidGroup.crossing_one_one]
  exact BraidGroup.shift_gen (k := 2) 1 _ (i := 0) (by decide)

/-- For three colors, the left side of the Yang–Baxter equation has the braid `σ₀ σ₁ σ₀`. -/
theorem braid_yangBaxterLeft (a b c : A) :
    (yangBaxterLeft (.of a) (.of b) (.of c)).braid =
      (BraidGroup.gen 0 * BraidGroup.gen 1 * BraidGroup.gen 0 : BraidGroup 3) := by
  change (1 : BraidGroup 3) * BraidGroup.cast (rfl : 3 = 3)
    (BraidGroup.juxt (BraidGroup.crossing 1 1) (1 : BraidGroup 1) * BraidGroup.cast (rfl : 3 = 3)
      ((1 : BraidGroup 3) * BraidGroup.cast (rfl : 3 = 3)
        (BraidGroup.juxt (1 : BraidGroup 1) (BraidGroup.crossing 1 1) *
          BraidGroup.cast (rfl : 3 = 3) ((1 : BraidGroup 3) * BraidGroup.cast (rfl : 3 = 3)
            (BraidGroup.juxt (BraidGroup.crossing 1 1) (1 : BraidGroup 1) *
              BraidGroup.cast (rfl : 3 = 3) (1 : BraidGroup 3)))))) = _
  simp only [BraidGroup.cast_rfl, one_mul, mul_one, juxt_crossing_one_one_one,
    juxt_one_crossing_one_one, mul_assoc]

/-- For three colors, the right side of the Yang–Baxter equation has the braid `σ₁ σ₀ σ₁`. -/
theorem braid_yangBaxterRight (a b c : A) :
    (yangBaxterRight (.of a) (.of b) (.of c)).braid =
      (BraidGroup.gen 1 * BraidGroup.gen 0 * BraidGroup.gen 1 : BraidGroup 3) := by
  change BraidGroup.juxt (1 : BraidGroup 1) (BraidGroup.crossing 1 1) *
    BraidGroup.cast (rfl : 3 = 3) ((1 : BraidGroup 3) * BraidGroup.cast (rfl : 3 = 3)
      (BraidGroup.juxt (BraidGroup.crossing 1 1) (1 : BraidGroup 1) *
        BraidGroup.cast (rfl : 3 = 3) ((1 : BraidGroup 3) * BraidGroup.cast (rfl : 3 = 3)
          (BraidGroup.juxt (1 : BraidGroup 1) (BraidGroup.crossing 1 1))))) = _
  simp only [BraidGroup.cast_rfl, one_mul, juxt_crossing_one_one_one,
    juxt_one_crossing_one_one, mul_assoc]

/-- For three colors, the two sides of the Yang–Baxter equation have the same braid, by the
braid relation `σ₀ σ₁ σ₀ = σ₁ σ₀ σ₁` of `B_3`. -/
theorem braid_yangBaxterLeft_eq_braid_yangBaxterRight (a b c : A) :
    (yangBaxterLeft (.of a) (.of b) (.of c)).braid =
      (yangBaxterRight (.of a) (.of b) (.of c)).braid := by
  rw [braid_yangBaxterLeft, braid_yangBaxterRight]
  exact BraidGroup.gen_braid (by decide)

section Soundness

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C] [BraidedCategory C]

/-- The two sides of the Yang–Baxter equation for three colors have the same interpretation in
every braided monoidal category. -/
theorem interp_yangBaxterLeft_eq_interp_yangBaxterRight (F : A → C) (a b c : A) :
    (yangBaxterLeft (.of a) (.of b) (.of c)).interp F =
      (yangBaxterRight (.of a) (.of b) (.of c)).interp F :=
  interp_eq_of_coloredBraid_eq
    (coloredBraid_eq_iff_braid_eq.mpr (braid_yangBaxterLeft_eq_braid_yangBaxterRight a b c)) F

/-- The Yang–Baxter equation in a braided monoidal category, from the braid relation of `B_3`
and the coherence theorem. The colors are the objects of the category. -/
example (X Y Z : C) :
    (α_ X Y Z).inv ≫ (β_ X Y).hom ▷ Z ≫ (α_ Y X Z).hom ≫ Y ◁ (β_ X Z).hom ≫
        (α_ Y Z X).inv ≫ (β_ Y Z).hom ▷ X ≫ (α_ Z Y X).hom =
      X ◁ (β_ Y Z).hom ≫ (α_ X Z Y).inv ≫ (β_ X Z).hom ▷ Y ≫ (α_ Z X Y).hom ≫
        Z ◁ (β_ X Y).hom :=
  interp_yangBaxterLeft_eq_interp_yangBaxterRight (A := C) (fun X ↦ X) X Y Z

end Soundness

/-! ## Two strands: equations that fail -/

/-- The double braiding of two colors and the identity do not have the same interpretation in
every braided monoidal category: the braid of the double braiding is `σ₀ σ₀ ≠ 1`. -/
theorem not_forall_interp_β_hom_comp_β_hom_eq (a b : A) :
    ¬ ∀ (C : Type (max u u₁)) [Category.{v₁} C] [MonoidalCategory C] [BraidedCategory C]
      (F : A → C),
      ((β_hom (.of a) (.of b)).comp (β_hom (.of b) (.of a))).interp F =
        (FormalArrow.id ((FreeMonoidalCategory.of a).tensor (.of b))).interp F :=
  fun h ↦ ColoredBraid.braiding_comp_braiding_ne_id a b (coloredBraid_eq_of_interp_eq h)

/-- The braiding of a color with itself and the identity do not have the same interpretation in
every braided monoidal category: the braid of the braiding is `σ₀ ≠ 1`. -/
theorem not_forall_interp_β_hom_self_eq (a : A) :
    ¬ ∀ (C : Type (max u u₁)) [Category.{v₁} C] [MonoidalCategory C] [BraidedCategory C]
      (F : A → C),
      (β_hom (.of a) (.of a)).interp F =
        (FormalArrow.id ((FreeMonoidalCategory.of a).tensor (.of a))).interp F :=
  fun h ↦ ColoredBraid.braiding_of_self_ne_id a (coloredBraid_eq_of_interp_eq h)

end FormalArrow

/-- The braiding is not a symmetry in every braided monoidal category. -/
theorem not_forall_braiding_comp_braiding_eq_id :
    ¬ ∀ (C : Type u₁) [Category.{v₁} C] [MonoidalCategory C] [BraidedCategory C] (X Y : C),
      (β_ X Y).hom ≫ (β_ Y X).hom = 𝟙 (X ⊗ Y) :=
  fun h ↦ FormalArrow.not_forall_interp_β_hom_comp_β_hom_eq.{v₁, u₁, 0} (A := Bool) true false
    fun C _ _ _ F ↦ h C (F true) (F false)

/-- The braiding of an object with itself is not the identity in every braided monoidal
category. -/
theorem not_forall_braiding_self_eq_id :
    ¬ ∀ (C : Type u₁) [Category.{v₁} C] [MonoidalCategory C] [BraidedCategory C] (X : C),
      (β_ X X).hom = 𝟙 (X ⊗ X) :=
  fun h ↦ FormalArrow.not_forall_interp_β_hom_self_eq.{v₁, u₁, 0} (A := PUnit) PUnit.unit
    fun C _ _ _ F ↦ h C (F PUnit.unit)

/-! ## Axiom audit -/

/-- info: 'ProjectEpisteme.FormalArrow.interp_yangBaxterLeft_eq_interp_yangBaxterRight' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalArrow.interp_yangBaxterLeft_eq_interp_yangBaxterRight

/-- info: 'ProjectEpisteme.not_forall_braiding_comp_braiding_eq_id' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms not_forall_braiding_comp_braiding_eq_id

/-- info: 'ProjectEpisteme.not_forall_braiding_self_eq_id' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms not_forall_braiding_self_eq_id

end ProjectEpisteme
