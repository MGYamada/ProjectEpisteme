/-
Copyright (c) 2026 Masahiko G. Yamada. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.CategoryTheory.Category.ULift
public import Mathlib.CategoryTheory.Monoidal.Braided.Transport
public import ProjectEpisteme.Monoidal.ColoredBraidUniversal
public import ProjectEpisteme.Monoidal.FormalArrow

/-!
# Coherence for braided monoidal categories

Library layer of the Monoidal track, phase 2D of the design and Phase 4 of the Joyal–Street
roadmap (`docs/Project_Episteme_Joyal_Street_Coherence_Roadmap.md`, §2.4).

Source: A. Joyal and R. Street, "Braided monoidal categories", Macquarie Mathematics Report
860081 (1986), §4, p. 20, after Theorem 4: to test whether a diagram built up from `a`, `r`,
`l`, `c` commutes in all braided monoidal categories, it suffices to see that each leg of the
diagram has the same underlying braid. Ledger: `docs/ledger/js/JS86.md`, row JS86-S4-R03, which
is verified with `FormalArrow.interp_eq_of_coloredBraid_eq`. The source deduces the statement
from the faithfulness of a functor `Γ` from the free braided monoidal category on one object to
the braid category (row JS86-S4-R02). This file does not construct that free category: the
formal arrows of `Monoidal/FormalArrow.lean` are syntax, and they have colors.

This file proves the statement and its converse, for a type `A` of colors. For two formal arrows
`f g : X ⟶ᵇ Y` between the same parenthesized tensor expressions over `A`:

```
(∀ C [braided monoidal] (F : A → C), f.interp F = g.interp F) ↔ f.coloredBraid = g.coloredBraid
```

(`FormalArrow.interp_eq_iff_coloredBraid_eq`), and the colored braids are equal exactly when
their braids are the same element of a braid group (`FormalArrow.interp_eq_iff_braid_eq`).

## Construction

* `FormalArrow.word X` is the word of the colors of a formal object `X`, from left to right:
  its interpretation in the colored braid category for the family `ColoredBraid.of` of the
  one-letter words.
* `FormalArrow.coloredBraid f : word X ⟶ word Y` is the interpretation of `f` in the colored
  braid category for the same family, and `FormalArrow.braid f` is its braid. The associators
  and the unitors have the identity braid, and the braiding of `X` and `Y` has the block
  crossing of the lengths of their words.
* **Soundness** (`interp_eq_of_coloredBraid_eq`). The interpretation `ColoredBraid.interp F` of
  the colored braids is a braided functor, and its value at a one-letter word is the letter, up
  to the right unitor (`ColoredBraid.interpObjOfIso`, the counit of the universal property).
  So `FormalArrow.interp_eq_of_map_interp_eq` applies: the interpretation of `f` for `F` is the
  image of the colored braid of `f` under `ColoredBraid.interp F`, up to the isomorphisms
  `wordComparison F` (`interp_map_coloredBraid`).
* **Completeness** (`coloredBraid_eq_of_interp_eq`). The colored braid category is itself a
  braided monoidal category, and the interpretation of `f` in it is the colored braid of `f`.
  It has its objects in `Type u` and its morphisms in `Type`, for `A : Type u`. For categories
  in other universes, mathlib's `Monoidal.Transported` moves its braided monoidal structure
  along the equivalence with `ULift (ULiftHom (ColoredBraid A))`, and
  `FormalArrow.interp_eq_of_map_interp_eq` applies to the inverse of that equivalence.

## Main declarations

* `FormalArrow.word`, `FormalArrow.coloredBraid`, `FormalArrow.braid`.
* `FormalArrow.wordComparison`, `FormalArrow.interp_map_coloredBraid`.
* `FormalArrow.interp_eq_of_coloredBraid_eq`, `FormalArrow.coloredBraid_eq_of_interp_eq`.
* `FormalArrow.interp_eq_iff_coloredBraid_eq`, `FormalArrow.interp_eq_iff_braid_eq`.

## Size, choice and computability

`A : Type u`. Soundness holds for a braided monoidal category `C : Type u₁` with morphisms in
`Type v₁`, for all `u₁` and `v₁`. Completeness and the two equivalences quantify over the
categories `C : Type (max u u₁)` with morphisms in `Type v₁`: the objects are in a universe at
least that of the colors, because the proof evaluates in a copy of the colored braid category.
No definition is marked `noncomputable`.
-/

@[expose] public section

namespace ProjectEpisteme

open CategoryTheory MonoidalCategory BraidedCategory
open FreeMonoidalCategory (projectObj)

universe v₁ u₁ u

namespace FormalArrow

variable {A : Type u}

/-! ## The colored braid of a formal arrow -/

/-- The word of a formal object: its colors from left to right. It is the interpretation of
the formal object in the colored braid category, for the family of the one-letter words. -/
abbrev word (X : FreeMonoidalCategory A) : ColoredBraid A :=
  projectObj ColoredBraid.of X

/-- The colored braid of a formal arrow: its interpretation in the colored braid category, for
the family of the one-letter words. -/
def coloredBraid {X Y : FreeMonoidalCategory A} (f : X ⟶ᵇ Y) : word X ⟶ word Y :=
  f.interp ColoredBraid.of

/-- The braid of a formal arrow, on the strands of the word of its source. -/
def braid {X Y : FreeMonoidalCategory A} (f : X ⟶ᵇ Y) : BraidGroup (word X).len :=
  f.coloredBraid.braid

theorem coloredBraid_braid {X Y : FreeMonoidalCategory A} (f : X ⟶ᵇ Y) :
    f.coloredBraid.braid = f.braid :=
  rfl

/-- Two formal arrows have the same colored braid exactly when they have the same braid. -/
theorem coloredBraid_eq_iff_braid_eq {X Y : FreeMonoidalCategory A} {f g : X ⟶ᵇ Y} :
    f.coloredBraid = g.coloredBraid ↔ f.braid = g.braid :=
  ⟨fun h ↦ congrArg ColoredBraid.Hom.braid h, ColoredBraid.hom_ext⟩

/-! ## The braid of each formal arrow -/

/-- The words of the source and of the target of a formal arrow have the same length. -/
theorem len_word_eq {X Y : FreeMonoidalCategory A} (f : X ⟶ᵇ Y) : (word X).len = (word Y).len :=
  f.coloredBraid.len_eq

@[simp]
theorem braid_id (X : FreeMonoidalCategory A) : (FormalArrow.id X).braid = 1 :=
  rfl

@[simp]
theorem braid_α_hom (X Y Z : FreeMonoidalCategory A) : (α_hom X Y Z).braid = 1 :=
  rfl

@[simp]
theorem braid_α_inv (X Y Z : FreeMonoidalCategory A) : (α_inv X Y Z).braid = 1 :=
  rfl

@[simp]
theorem braid_l_hom (X : FreeMonoidalCategory A) : (l_hom X).braid = 1 :=
  rfl

@[simp]
theorem braid_l_inv (X : FreeMonoidalCategory A) : (l_inv X).braid = 1 :=
  rfl

@[simp]
theorem braid_ρ_hom (X : FreeMonoidalCategory A) : (ρ_hom X).braid = 1 :=
  rfl

@[simp]
theorem braid_ρ_inv (X : FreeMonoidalCategory A) : (ρ_inv X).braid = 1 :=
  rfl

/-- The braid of the braiding of `X` and `Y` is the block crossing: the strands of the word of
`X` pass across the strands of the word of `Y`. -/
@[simp]
theorem braid_β_hom (X Y : FreeMonoidalCategory A) :
    (β_hom X Y).braid = BraidGroup.crossing (word X).len (word Y).len :=
  rfl

/-- The braid of the inverse of the braiding of `X` and `Y` is the inverse of the block
crossing, on the strands of the word of `Y ⊗ X`. -/
@[simp]
theorem braid_β_inv (X Y : FreeMonoidalCategory A) :
    (β_inv X Y).braid = BraidGroup.cast (Nat.add_comm (word X).len (word Y).len)
      (BraidGroup.crossing (word X).len (word Y).len)⁻¹ :=
  rfl

/-- The braid of a composite is the product of the braids, in diagrammatic order, with the
second braid renamed to the strands of the first source. -/
@[simp]
theorem braid_comp {X Y Z : FreeMonoidalCategory A} (f : X ⟶ᵇ Y) (g : Y ⟶ᵇ Z) :
    (f.comp g).braid = f.braid * BraidGroup.cast f.len_word_eq.symm g.braid :=
  rfl

@[simp]
theorem braid_whiskerLeft (X : FreeMonoidalCategory A) {Y₁ Y₂ : FreeMonoidalCategory A}
    (f : Y₁ ⟶ᵇ Y₂) :
    (f.whiskerLeft X).braid = BraidGroup.juxt (1 : BraidGroup (word X).len) f.braid :=
  rfl

@[simp]
theorem braid_whiskerRight {X₁ X₂ : FreeMonoidalCategory A} (f : X₁ ⟶ᵇ X₂)
    (Y : FreeMonoidalCategory A) :
    (f.whiskerRight Y).braid = BraidGroup.juxt f.braid (1 : BraidGroup (word Y).len) :=
  rfl

/-- The braid of a tensor product is the juxtaposition of the braids. -/
@[simp]
theorem braid_tensor {W X Y Z : FreeMonoidalCategory A} (f : W ⟶ᵇ Y) (g : X ⟶ᵇ Z) :
    (f.tensor g).braid = BraidGroup.juxt f.braid g.braid :=
  rfl

/-! ## Soundness -/

section Soundness

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C] [BraidedCategory C]

/-- The comparison between the interpretation of the word of a formal object and the
interpretation of the formal object. The first is the tensor product of the letters, nested to
the right and ending with the unit, and the second follows the parentheses of the formal
object. -/
def wordComparison (F : A → C) (X : FreeMonoidalCategory A) :
    (ColoredBraid.interp F).obj (word X) ⟶ projectObj F X :=
  mapProjectObj (ColoredBraid.interp F) (fun a ↦ (ColoredBraid.interpObjOfIso F a).hom) X

instance isIso_wordComparison (F : A → C) (X : FreeMonoidalCategory A) :
    IsIso (wordComparison F X) :=
  isIso_mapProjectObj (ColoredBraid.interp F) (fun a ↦ (ColoredBraid.interpObjOfIso F a).hom) X

/-- The interpretation of a formal arrow in a braided monoidal category is the image of its
colored braid under the interpretation of the colored braids, up to the comparisons at its
source and its target. -/
theorem interp_map_coloredBraid (F : A → C) {X Y : FreeMonoidalCategory A} (f : X ⟶ᵇ Y) :
    (ColoredBraid.interp F).map f.coloredBraid ≫ wordComparison F Y =
      wordComparison F X ≫ f.interp F :=
  map_interp_comp_mapProjectObj (ColoredBraid.interp F)
    (fun a ↦ (ColoredBraid.interpObjOfIso F a).hom) f

/-- The interpretation of a formal arrow, in terms of its colored braid. -/
theorem interp_eq_inv_comp_map_coloredBraid (F : A → C) {X Y : FreeMonoidalCategory A}
    (f : X ⟶ᵇ Y) :
    f.interp F = inv (wordComparison F X) ≫ (ColoredBraid.interp F).map f.coloredBraid ≫
      wordComparison F Y := by
  rw [interp_map_coloredBraid, IsIso.inv_hom_id_assoc]

/-- `JS86-S4-R03` Soundness of the braid as an invariant: two formal arrows with the same
colored braid have the same interpretation in every braided monoidal category, for every family
of objects. -/
theorem interp_eq_of_coloredBraid_eq {X Y : FreeMonoidalCategory A} {f g : X ⟶ᵇ Y}
    (h : f.coloredBraid = g.coloredBraid) (F : A → C) : f.interp F = g.interp F := by
  rw [interp_eq_inv_comp_map_coloredBraid, interp_eq_inv_comp_map_coloredBraid, h]

end Soundness

/-! ## Completeness -/

attribute [local instance] uliftCategory in
/-- Completeness of the braid as an invariant: two formal arrows with the same interpretation
in every braided monoidal category, for every family of objects, have the same colored braid.
The categories are those with objects in `Type (max u u₁)` and morphisms in `Type v₁`. -/
theorem coloredBraid_eq_of_interp_eq {X Y : FreeMonoidalCategory A} {f g : X ⟶ᵇ Y}
    (h : ∀ (C : Type (max u u₁)) [Category.{v₁} C] [MonoidalCategory C] [BraidedCategory C]
      (F : A → C), f.interp F = g.interp F) :
    f.coloredBraid = g.coloredBraid := by
  let e : ColoredBraid A ≌ ULift.{u₁} (ULiftHom.{v₁} (ColoredBraid A)) :=
    ULiftHom.equiv.trans ULift.equivalence
  exact interp_eq_of_map_interp_eq (Monoidal.equivalenceTransported e).inverse
    (fun a ↦ e.unitIso.symm.app (ColoredBraid.of a))
    (congrArg _ (h (Monoidal.Transported e) fun a ↦ e.functor.obj (ColoredBraid.of a)))

/-! ## The coherence theorem -/

/-- Coherence for braided monoidal categories. Two formal arrows between the same parenthesized
tensor expressions over a type of colors, built from identities, associators, unitors, braidings
and their inverses by composition and tensor product, have the same interpretation in every
braided monoidal category for every family of objects exactly when they have the same colored
braid. The categories are those with objects in `Type (max u u₁)` and morphisms in `Type v₁`.
The direction from the braids to the interpretations holds in all universes
(`interp_eq_of_coloredBraid_eq`). -/
theorem interp_eq_iff_coloredBraid_eq {X Y : FreeMonoidalCategory A} (f g : X ⟶ᵇ Y) :
    (∀ (C : Type (max u u₁)) [Category.{v₁} C] [MonoidalCategory C] [BraidedCategory C]
      (F : A → C), f.interp F = g.interp F) ↔ f.coloredBraid = g.coloredBraid :=
  ⟨coloredBraid_eq_of_interp_eq, fun h _ _ _ _ F ↦ interp_eq_of_coloredBraid_eq h F⟩

/-- Coherence for braided monoidal categories, with the braid as an element of the braid group
on the strands of the word of the source. -/
theorem interp_eq_iff_braid_eq {X Y : FreeMonoidalCategory A} (f g : X ⟶ᵇ Y) :
    (∀ (C : Type (max u u₁)) [Category.{v₁} C] [MonoidalCategory C] [BraidedCategory C]
      (F : A → C), f.interp F = g.interp F) ↔ f.braid = g.braid :=
  (interp_eq_iff_coloredBraid_eq f g).trans coloredBraid_eq_iff_braid_eq

end FormalArrow

/-! ## Axiom audit -/

/-- info: 'ProjectEpisteme.FormalArrow.interp_eq_of_coloredBraid_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms FormalArrow.interp_eq_of_coloredBraid_eq

/-- info: 'ProjectEpisteme.FormalArrow.coloredBraid_eq_of_interp_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms FormalArrow.coloredBraid_eq_of_interp_eq

/-- info: 'ProjectEpisteme.FormalArrow.interp_eq_iff_coloredBraid_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms FormalArrow.interp_eq_iff_coloredBraid_eq

/-- info: 'ProjectEpisteme.FormalArrow.interp_eq_iff_braid_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms FormalArrow.interp_eq_iff_braid_eq

end ProjectEpisteme
