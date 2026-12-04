/-
Copyright (c) 2026 Masahiko G. Yamada. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import ProjectEpisteme.Monoidal.BraidedCoherence

/-!
# The braid of a formal arrow, as a word in the generators

Library layer of the Monoidal track, phase 2D of the design and Phase 4 of the Joyal–Street
roadmap (`docs/Project_Episteme_Joyal_Street_Coherence_Roadmap.md`, §2.4).

`FormalArrow.braid f` is an element of the braid group on the strands of the word of the source
of `f`. Its rules (`braid_comp`, `braid_tensor` and the others in
`Monoidal/BraidedCoherence.lean`) rename the generators along equalities of strand counts,
because the words of `(X ⊗ Y) ⊗ Z` and `X ⊗ (Y ⊗ Z)` have the lengths `(m + n) + p` and
`m + (n + p)`. This file computes the same braid without renamings.

`FormalArrow.braidAt f s` is the braid of `f` placed among `N` strands, with the first strand
of the source of `f` at the position `s`. It is a product of the block crossings
`BraidGroup.cross`, which are words in the generators `BraidGroup.gen i` of one group
`BraidGroup N`:

* an associator or a unitor gives `1`;
* the braiding of `X` and `Y` gives `cross s m n`, for the lengths `m` and `n` of the words of
  `X` and `Y`, and its inverse gives the inverse;
* a composite gives the product, in diagrammatic order, at the same position;
* `X ◁ f` gives the braid of `f` at the position `s + m`, and `f ▷ Y` at the position `s`;
* `f ⊗ g` gives the product of the braid of `f` at `s` and the braid of `g` at `s + m`, for the
  length `m` of the word of the source of `f`.

`FormalArrow.shift_braid` says that this is the braid of `f` placed at the position `s`, and
`FormalArrow.braid_eq_braidAt` is the case `s = 0`: `f.braid = f.braidAt 0`. So two formal
arrows have the same interpretation in every braided monoidal category when their words
`braidAt 0` are equal (`FormalArrow.interp_eq_of_braidAt_eq`). The source of these statements
is the coherence result of Joyal–Street 1986, §4, p. 20 (ledger row JS86-S4-R03); this file has
no ledger row of its own.

## Main declarations

* `FormalArrow.braidAt`.
* `FormalArrow.shift_braid`, `FormalArrow.braid_eq_braidAt`,
  `FormalArrow.braid_eq_iff_braidAt_eq`.
* `FormalArrow.interp_eq_of_braidAt_eq`.

## Size, choice and computability

As in `Monoidal/BraidedCoherence.lean`. No definition is marked `noncomputable`.
-/

@[expose] public section

namespace ProjectEpisteme

open CategoryTheory MonoidalCategory

universe v₁ u₁ u

namespace FormalArrow

variable {A : Type u} {N : ℕ}

/-! ## The lengths of the words -/

@[simp]
theorem len_word_of (a : A) : (word (FreeMonoidalCategory.of a)).len = 1 :=
  rfl

@[simp]
theorem len_word_unit : (word (FreeMonoidalCategory.unit : FreeMonoidalCategory A)).len = 0 :=
  rfl

@[simp]
theorem len_word_tensor (X Y : FreeMonoidalCategory A) :
    (word (X.tensor Y)).len = (word X).len + (word Y).len :=
  rfl

/-! ## The braid at a position -/

/-- The braid of a formal arrow placed among `N` strands, with the first strand of its source at
the position `s`: a product of block crossings in `BraidGroup N`. -/
def braidAt : ∀ {X Y : FreeMonoidalCategory A}, (X ⟶ᵇ Y) → ℕ → BraidGroup N
  | _, _, .id _, _ => 1
  | _, _, .α_hom _ _ _, _ => 1
  | _, _, .α_inv _ _ _, _ => 1
  | _, _, .l_hom _, _ => 1
  | _, _, .l_inv _, _ => 1
  | _, _, .ρ_hom _, _ => 1
  | _, _, .ρ_inv _, _ => 1
  | _, _, .β_hom X Y, s => BraidGroup.cross s (word X).len (word Y).len
  | _, _, .β_inv X Y, s => (BraidGroup.cross s (word X).len (word Y).len)⁻¹
  | _, _, .comp f g, s => braidAt f s * braidAt g s
  | _, _, .whiskerLeft X f, s => braidAt f (s + (word X).len)
  | _, _, .whiskerRight f _, s => braidAt f s
  | _, _, .tensor (W := W) f g, s => braidAt f s * braidAt g (s + (word W).len)

@[simp]
theorem braidAt_id (X : FreeMonoidalCategory A) (s : ℕ) :
    ((FormalArrow.id X).braidAt s : BraidGroup N) = 1 :=
  rfl

@[simp]
theorem braidAt_α_hom (X Y Z : FreeMonoidalCategory A) (s : ℕ) :
    ((α_hom X Y Z).braidAt s : BraidGroup N) = 1 :=
  rfl

@[simp]
theorem braidAt_α_inv (X Y Z : FreeMonoidalCategory A) (s : ℕ) :
    ((α_inv X Y Z).braidAt s : BraidGroup N) = 1 :=
  rfl

@[simp]
theorem braidAt_l_hom (X : FreeMonoidalCategory A) (s : ℕ) :
    ((l_hom X).braidAt s : BraidGroup N) = 1 :=
  rfl

@[simp]
theorem braidAt_l_inv (X : FreeMonoidalCategory A) (s : ℕ) :
    ((l_inv X).braidAt s : BraidGroup N) = 1 :=
  rfl

@[simp]
theorem braidAt_ρ_hom (X : FreeMonoidalCategory A) (s : ℕ) :
    ((ρ_hom X).braidAt s : BraidGroup N) = 1 :=
  rfl

@[simp]
theorem braidAt_ρ_inv (X : FreeMonoidalCategory A) (s : ℕ) :
    ((ρ_inv X).braidAt s : BraidGroup N) = 1 :=
  rfl

/-- The braiding of `X` and `Y` at the position `s`: the strands of the word of `X`, which start
at `s`, pass across the strands of the word of `Y`. -/
@[simp]
theorem braidAt_β_hom (X Y : FreeMonoidalCategory A) (s : ℕ) :
    ((β_hom X Y).braidAt s : BraidGroup N) = BraidGroup.cross s (word X).len (word Y).len :=
  rfl

@[simp]
theorem braidAt_β_inv (X Y : FreeMonoidalCategory A) (s : ℕ) :
    ((β_inv X Y).braidAt s : BraidGroup N) =
      (BraidGroup.cross s (word X).len (word Y).len)⁻¹ :=
  rfl

/-- A composite at the position `s`: the product in diagrammatic order, without a renaming. -/
@[simp]
theorem braidAt_comp {X Y Z : FreeMonoidalCategory A} (f : X ⟶ᵇ Y) (g : Y ⟶ᵇ Z) (s : ℕ) :
    ((f.comp g).braidAt s : BraidGroup N) = f.braidAt s * g.braidAt s :=
  rfl

/-- `X ◁ f` at the position `s`: the braid of `f` after the strands of the word of `X`. -/
@[simp]
theorem braidAt_whiskerLeft (X : FreeMonoidalCategory A) {Y₁ Y₂ : FreeMonoidalCategory A}
    (f : Y₁ ⟶ᵇ Y₂) (s : ℕ) :
    ((f.whiskerLeft X).braidAt s : BraidGroup N) = f.braidAt (s + (word X).len) :=
  rfl

@[simp]
theorem braidAt_whiskerRight {X₁ X₂ : FreeMonoidalCategory A} (f : X₁ ⟶ᵇ X₂)
    (Y : FreeMonoidalCategory A) (s : ℕ) :
    ((f.whiskerRight Y).braidAt s : BraidGroup N) = f.braidAt s :=
  rfl

/-- `f ⊗ g` at the position `s`: the braid of `f`, and the braid of `g` after the strands of the
word of the source of `f`. -/
@[simp]
theorem braidAt_tensor {W X Y Z : FreeMonoidalCategory A} (f : W ⟶ᵇ Y) (g : X ⟶ᵇ Z) (s : ℕ) :
    ((f.tensor g).braidAt s : BraidGroup N) = f.braidAt s * g.braidAt (s + (word W).len) :=
  rfl

/-! ## Comparison with the braid -/

/-- The bound that places the block crossing of two words at the position `0`. -/
private theorem zero_add_len_le (X Y : FreeMonoidalCategory A) :
    0 + (word X).len + (word Y).len ≤ (word X).len + (word Y).len := by
  omega

/-- The braid of a formal arrow, placed at the position `s` among `N` strands, is the product
of block crossings `braidAt`. -/
theorem shift_braid {X Y : FreeMonoidalCategory A} (f : X ⟶ᵇ Y) (s : ℕ)
    (h : s + (word X).len ≤ N) : BraidGroup.shift s h f.braid = f.braidAt s := by
  induction f generalizing s with
  | id X => exact map_one _
  | α_hom X Y Z => exact map_one _
  | α_inv X Y Z => exact map_one _
  | l_hom X => exact map_one _
  | l_inv X => exact map_one _
  | ρ_hom X => exact map_one _
  | ρ_inv X => exact map_one _
  | β_hom X Y => exact BraidGroup.shift_cross s h (t := 0) (zero_add_len_le X Y)
  | β_inv X Y =>
    exact (BraidGroup.shift_cast _ s h _).trans <| (map_inv _ _).trans <|
      congrArg Inv.inv (BraidGroup.shift_cross s _ (t := 0) (zero_add_len_le X Y))
  | comp f g ihf ihg =>
    exact (map_mul _ _ _).trans <| congrArg₂ (· * ·) (ihf s h) <|
      (BraidGroup.shift_cast _ s h _).trans (ihg s _)
  | whiskerLeft X f ih =>
    exact (BraidGroup.shift_juxt s h 1 f.braid).trans <|
      (congrArg (· * _) (map_one _)).trans <| (one_mul _).trans (ih _ _)
  | whiskerRight f Y ih =>
    exact (BraidGroup.shift_juxt s h f.braid 1).trans <|
      (congrArg (_ * ·) (map_one _)).trans <| (mul_one _).trans (ih s _)
  | tensor f g ihf ihg =>
    exact (BraidGroup.shift_juxt s h f.braid g.braid).trans <|
      congrArg₂ (· * ·) (ihf s _) (ihg _ _)

/-- The braid of a formal arrow is the product of block crossings `braidAt` at the position
`0`, among the strands of the word of its source. -/
theorem braid_eq_braidAt {X Y : FreeMonoidalCategory A} (f : X ⟶ᵇ Y) : f.braid = f.braidAt 0 :=
  (BraidGroup.shift_zero (Nat.zero_add _).le f.braid).symm.trans (shift_braid f 0 _)

/-- Two formal arrows have the same braid exactly when their products of block crossings are
equal. -/
theorem braid_eq_iff_braidAt_eq {X Y : FreeMonoidalCategory A} (f g : X ⟶ᵇ Y) :
    f.braid = g.braid ↔ (f.braidAt 0 : BraidGroup (word X).len) = g.braidAt 0 := by
  rw [braid_eq_braidAt f, braid_eq_braidAt g]

/-- Two formal arrows whose products of block crossings are equal have the same interpretation
in every braided monoidal category, for every family of objects. -/
theorem interp_eq_of_braidAt_eq {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C]
    [BraidedCategory C] {X Y : FreeMonoidalCategory A} {f g : X ⟶ᵇ Y}
    (h : (f.braidAt 0 : BraidGroup (word X).len) = g.braidAt 0) (F : A → C) :
    f.interp F = g.interp F :=
  interp_eq_of_coloredBraid_eq
    (coloredBraid_eq_iff_braid_eq.mpr ((braid_eq_iff_braidAt_eq f g).mpr h)) F

end FormalArrow

end ProjectEpisteme
