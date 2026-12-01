/-
Copyright (c) 2026 Masahiko G. Yamada. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.CategoryTheory.Endomorphism
public import Mathlib.CategoryTheory.Groupoid
public import Mathlib.CategoryTheory.Monoidal.Braided.Basic
public import Mathlib.Data.Fin.Tuple.Basic
public import ProjectEpisteme.Braid.Crossing

/-!
# The colored braid category

Library layer of the Monoidal track, phase 2C of the design and Phase 2 of the Joyal–Street
roadmap (`docs/Project_Episteme_Joyal_Street_Coherence_Roadmap.md`, §2.3).

Source: A. Joyal and R. Street, "Braided monoidal categories", Macquarie Mathematics Report
860081 (1986), §2, Example 2 ("The braid category"), pp. 5–8. The source's braid category has
the natural numbers as objects and the braid groups as hom-sets, with addition of braids as a
strict tensor product and the block crossings as braiding. This file builds the category for a
type `A` of colors, which labels the strands. The source's category is the case of one color.
Ledger: `docs/ledger/js/JS86.md`.

## Main declarations

* `ColoredBraid A`: a word in `A`, as a length `len` and a function `color : Fin len → A`.
  `ColoredBraid.equivList` identifies words with lists.
* `ColoredBraid.Hom X Y`: a braid on `X.len` strands with `X.len = Y.len` and
  `Y.color i = X.color (toPerm braid i)`. `ColoredBraid.category` composes by the product of the
  braids, and `ColoredBraid.groupoid` inverts every morphism.
* `ColoredBraid.monoidalCategory`: concatenation of words and juxtaposition of braids, with the
  empty word as unit. The associator and the unitors are identity braids, and they are identity
  arrows (`associator_hom_eq_eqToHom`, `leftUnitor_hom_eq_eqToHom`,
  `rightUnitor_hom_eq_eqToHom`).
* `ColoredBraid.braidedCategory`: the braiding is the block crossing.
* `ColoredBraid.nonempty_hom_iff`: there is a morphism from `X` to `Y` exactly when `Y` is a
  rearrangement of `X`.
* `ColoredBraid.lenEquiv`, `ColoredBraid.homEquivOfSubsingleton`, `ColoredBraid.endMulEquiv`:
  the case of one color.

## Conventions

* The composite `f ≫ g` has the braid `f.braid * g.braid`: products of braids are read in
  diagrammatic order (`comp_braid`, and `comp_braid_of_end` for endomorphisms).
* The letter of the target at position `i` is the letter of the source at position
  `toPerm f.braid i`. Letters are carried along the strands: the word `(a, b)` goes to `(b, a)`
  under the braiding of the two letters (`of_tensor_of_color`, `toPerm_braiding_of_of`).
* A morphism stores its braid on the strands of its source. The braid of the second morphism of
  a composite is renamed by `BraidGroup.cast` along the equality of the lengths, and every law
  of the category is an equation in one braid group (`hom_ext`).
* `(X ⊗ Y) ⊗ Z` and `X ⊗ (Y ⊗ Z)` are equal words, and the equality is propositional:
  `(m + n) + p` and `m + (n + p)` are different lengths for Lean. The category is therefore a
  `MonoidalCategory` whose associator is the identity braid, not a structure with definitional
  associativity.

## Size, choice and computability

For `A : Type u`, the words are in `Type u` and the hom-sets in `Type`, so `ColoredBraid A` is a
`Category.{0, u}`. No definition is marked `noncomputable`. The instances depend on `propext`,
`Classical.choice` and `Quot.sound` through the braid groups.
-/

@[expose] public section

namespace ProjectEpisteme

open CategoryTheory

universe u

/-- A word of colors: its length and its letters. The words are the objects of the colored braid
category. -/
structure ColoredBraid (A : Type u) : Type u where
  /-- The number of letters, which is the number of strands. -/
  len : ℕ
  /-- The letter at each position. -/
  color : Fin len → A

namespace ColoredBraid

variable {A : Type u}

/-- A morphism of the colored braid category: a braid on the strands of `X` whose permutation
carries the letters of `X` to those of `Y`. The letter of `Y` at position `i` is the letter of
`X` at position `toPerm braid i`, so `Y.color = X.color ∘ toPerm braid` up to the equality of
the lengths. -/
@[ext]
structure Hom (X Y : ColoredBraid A) : Type where
  /-- The underlying braid, on the strands of the source. -/
  braid : BraidGroup X.len
  /-- The two words have the same length. -/
  len_eq : X.len = Y.len
  /-- The permutation of the braid carries the letters of the source to those of the target. -/
  color_eq : ∀ i : Fin X.len,
    Y.color (Fin.cast len_eq i) = X.color (BraidGroup.toPerm X.len braid i)

/-- The identity braid. -/
protected def Hom.id (X : ColoredBraid A) : Hom X X where
  braid := 1
  len_eq := rfl
  color_eq i := by simp

/-- Composition is the product of the braids, with the second braid renamed to the strands of
the first source. -/
protected def Hom.comp {X Y Z : ColoredBraid A} (f : Hom X Y) (g : Hom Y Z) : Hom X Z where
  braid := f.braid * BraidGroup.cast f.len_eq.symm g.braid
  len_eq := f.len_eq.trans g.len_eq
  color_eq i := by
    rw [map_mul, Equiv.Perm.mul_apply, ← f.color_eq, BraidGroup.toPerm_cast]
    exact g.color_eq (Fin.cast f.len_eq i)

/-- `JS86-S2-D05` (Joyal–Street 1986, §2, Example 2, p. 6).
The colored braid category: the objects are the words in `A`, a morphism is a braid whose
permutation carries the letters of the source to those of the target, and composition is the
product of the braids. The source's braid category is the case of one color
(`lenEquiv`, `homEquivOfSubsingleton`, `isEmpty_hom_of_len_ne`, `endMulEquiv`). -/
instance category : Category.{0} (ColoredBraid A) where
  Hom := Hom
  id := Hom.id
  comp := Hom.comp
  id_comp f := by
    apply Hom.ext
    change (1 : BraidGroup _) * BraidGroup.cast rfl f.braid = f.braid
    rw [one_mul, BraidGroup.cast_rfl]
  comp_id f := by
    apply Hom.ext
    change f.braid * BraidGroup.cast f.len_eq.symm 1 = f.braid
    rw [map_one, mul_one]
  assoc f g h := by
    apply Hom.ext
    change f.braid * BraidGroup.cast f.len_eq.symm g.braid *
        BraidGroup.cast (f.len_eq.trans g.len_eq).symm h.braid =
      f.braid * BraidGroup.cast f.len_eq.symm
        (g.braid * BraidGroup.cast g.len_eq.symm h.braid)
    rw [map_mul, BraidGroup.cast_cast, mul_assoc]

@[simp]
theorem id_braid (X : ColoredBraid A) : (𝟙 X : X ⟶ X).braid = 1 :=
  rfl

@[simp]
theorem comp_braid {X Y Z : ColoredBraid A} (f : X ⟶ Y) (g : Y ⟶ Z) :
    (f ≫ g).braid = f.braid * BraidGroup.cast f.len_eq.symm g.braid :=
  rfl

/-- Morphisms with the same braid are equal. -/
@[ext]
theorem hom_ext {X Y : ColoredBraid A} {f g : X ⟶ Y} (h : f.braid = g.braid) : f = g :=
  Hom.ext h

/-- The inverse of a morphism: the inverse braid, renamed to the strands of the target. -/
def Hom.inv {X Y : ColoredBraid A} (f : X ⟶ Y) : Y ⟶ X where
  braid := BraidGroup.cast f.len_eq f.braid⁻¹
  len_eq := f.len_eq.symm
  color_eq i := by
    rw [BraidGroup.toPerm_cast, f.color_eq, map_inv]
    exact congrArg X.color (Equiv.apply_symm_apply _ _).symm

@[simp]
theorem inv_braid {X Y : ColoredBraid A} (f : X ⟶ Y) :
    f.inv.braid = BraidGroup.cast f.len_eq f.braid⁻¹ :=
  rfl

/-- The colored braid category is a groupoid. -/
instance groupoid : Groupoid.{0} (ColoredBraid A) where
  inv f := f.inv
  inv_comp f := by
    ext
    rw [comp_braid, inv_braid, id_braid, ← map_mul, inv_mul_cancel, map_one]
  comp_inv f := by
    ext
    rw [comp_braid, inv_braid, id_braid, BraidGroup.cast_cast, BraidGroup.cast_rfl,
      mul_inv_cancel]

/-- The identity braid as a morphism between two words with the same letters. The associator
and the unitors are of this form. -/
def ofEq {X Y : ColoredBraid A} (h : X.len = Y.len)
    (hc : ∀ i : Fin X.len, Y.color (Fin.cast h i) = X.color i) : X ⟶ Y where
  braid := 1
  len_eq := h
  color_eq i := by simpa using hc i

@[simp]
theorem ofEq_braid {X Y : ColoredBraid A} (h : X.len = Y.len)
    (hc : ∀ i : Fin X.len, Y.color (Fin.cast h i) = X.color i) : (ofEq h hc).braid = 1 :=
  rfl

/-- The isomorphism given by the identity braid between two words with the same letters. -/
def isoOfEq {X Y : ColoredBraid A} (h : X.len = Y.len)
    (hc : ∀ i : Fin X.len, Y.color (Fin.cast h i) = X.color i) : X ≅ Y where
  hom := ofEq h hc
  inv := ofEq h.symm fun i ↦ (hc (Fin.cast h.symm i)).symm
  hom_inv_id := by
    ext
    rw [comp_braid, ofEq_braid, ofEq_braid, map_one, mul_one, id_braid]
  inv_hom_id := by
    ext
    rw [comp_braid, ofEq_braid, ofEq_braid, map_one, mul_one, id_braid]

/-! ## The tensor product -/

open MonoidalCategory

/-- The concatenation of two words. -/
abbrev tensorObj (X Y : ColoredBraid A) : ColoredBraid A :=
  ⟨X.len + Y.len, Fin.append X.color Y.color⟩

/-- The empty word. -/
abbrev unit (A : Type u) : ColoredBraid A :=
  ⟨0, Fin.elim0⟩

/-- The tensor product of two morphisms: the juxtaposition of their braids. -/
def tensorHom {X X' Y Y' : ColoredBraid A} (f : X ⟶ X') (g : Y ⟶ Y') :
    tensorObj X Y ⟶ tensorObj X' Y' where
  braid := BraidGroup.juxt f.braid g.braid
  len_eq := congrArg₂ (· + ·) f.len_eq g.len_eq
  color_eq i := by
    refine Fin.addCases (fun j ↦ ?_) (fun j ↦ ?_) i
    · have h : Fin.cast (congrArg₂ (· + ·) f.len_eq g.len_eq) (Fin.castAdd Y.len j) =
          Fin.castAdd Y'.len (Fin.cast f.len_eq j) := Fin.ext rfl
      rw [BraidGroup.toPerm_juxt_castAdd, h]
      exact (Fin.append_left X'.color Y'.color _).trans
        ((f.color_eq j).trans (Fin.append_left X.color Y.color _).symm)
    · have h : Fin.cast (congrArg₂ (· + ·) f.len_eq g.len_eq) (Fin.natAdd X.len j) =
          Fin.natAdd X'.len (Fin.cast g.len_eq j) :=
        Fin.ext (congrArg (· + j.val) f.len_eq)
      rw [BraidGroup.toPerm_juxt_natAdd, h]
      exact (Fin.append_right X'.color Y'.color _).trans
        ((g.color_eq j).trans (Fin.append_right X.color Y.color _).symm)

instance monoidalCategoryStruct : MonoidalCategoryStruct (ColoredBraid A) where
  tensorObj := tensorObj
  tensorHom f g := tensorHom f g
  whiskerLeft X _ _ f := tensorHom (𝟙 X) f
  whiskerRight f Y := tensorHom f (𝟙 Y)
  tensorUnit := unit A
  associator X Y Z := isoOfEq (Nat.add_assoc X.len Y.len Z.len) fun i ↦
    (congrFun (Fin.append_assoc X.color Y.color Z.color) i).symm
  leftUnitor X := isoOfEq (Nat.zero_add X.len) fun i ↦
    (congrFun (Fin.elim0_append X.color) i).symm
  rightUnitor X := isoOfEq (Nat.add_zero X.len) fun i ↦
    (congrFun (Fin.append_elim0 X.color) i).symm

theorem tensorObj_len (X Y : ColoredBraid A) : (X ⊗ Y).len = X.len + Y.len :=
  rfl

theorem tensorObj_color (X Y : ColoredBraid A) :
    (X ⊗ Y).color = Fin.append X.color Y.color :=
  rfl

theorem tensorUnit_len : (𝟙_ (ColoredBraid A)).len = 0 :=
  rfl

@[simp]
theorem tensorHom_braid {X X' Y Y' : ColoredBraid A} (f : X ⟶ X') (g : Y ⟶ Y') :
    (f ⊗ₘ g).braid = BraidGroup.juxt f.braid g.braid :=
  rfl

@[simp]
theorem whiskerLeft_braid (X : ColoredBraid A) {Y Z : ColoredBraid A} (f : Y ⟶ Z) :
    (X ◁ f).braid = BraidGroup.juxt (1 : BraidGroup X.len) f.braid :=
  rfl

@[simp]
theorem whiskerRight_braid {X Y : ColoredBraid A} (f : X ⟶ Y) (Z : ColoredBraid A) :
    (f ▷ Z).braid = BraidGroup.juxt f.braid (1 : BraidGroup Z.len) :=
  rfl

@[simp]
theorem associator_hom_braid (X Y Z : ColoredBraid A) : (α_ X Y Z).hom.braid = 1 :=
  rfl

@[simp]
theorem associator_inv_braid (X Y Z : ColoredBraid A) : (α_ X Y Z).inv.braid = 1 :=
  rfl

@[simp]
theorem leftUnitor_hom_braid (X : ColoredBraid A) : (λ_ X).hom.braid = 1 :=
  rfl

@[simp]
theorem leftUnitor_inv_braid (X : ColoredBraid A) : (λ_ X).inv.braid = 1 :=
  rfl

@[simp]
theorem rightUnitor_hom_braid (X : ColoredBraid A) : (ρ_ X).hom.braid = 1 :=
  rfl

@[simp]
theorem rightUnitor_inv_braid (X : ColoredBraid A) : (ρ_ X).inv.braid = 1 :=
  rfl

/-- `JS86-S2-R02` (Joyal–Street 1986, §2, Example 2, p. 6).
The colored braid category is monoidal: the tensor product is concatenation of words and
juxtaposition of braids, the unit is the empty word, and the associator and the unitors are
identity braids. The structure is strict: the associator and the unitors are identity arrows
(`associator_hom_eq_eqToHom`, `leftUnitor_hom_eq_eqToHom`, `rightUnitor_hom_eq_eqToHom`). -/
instance monoidalCategory : MonoidalCategory (ColoredBraid A) :=
  MonoidalCategory.ofTensorHom
    (id_tensorHom_id := fun X Y ↦ by
      ext
      exact BraidGroup.juxt_one)
    (id_tensorHom := fun _ {_ _} _ ↦ rfl)
    (tensorHom_id := fun {_ _} _ _ ↦ rfl)
    (tensorHom_comp_tensorHom := fun f₁ f₂ g₁ g₂ ↦ by
      ext
      rw [comp_braid, tensorHom_braid, tensorHom_braid, tensorHom_braid, comp_braid,
        comp_braid, BraidGroup.juxt_mul, ← BraidGroup.cast_juxt])
    (associator_naturality := fun f₁ f₂ f₃ ↦ by
      ext
      rw [comp_braid, comp_braid, associator_hom_braid, associator_hom_braid, map_one, mul_one,
        one_mul, tensorHom_braid, tensorHom_braid, tensorHom_braid, tensorHom_braid,
        ← BraidGroup.juxt_assoc, BraidGroup.cast_cast, BraidGroup.cast_rfl])
    (leftUnitor_naturality := fun f ↦ by
      ext
      rw [comp_braid, comp_braid, leftUnitor_hom_braid, leftUnitor_hom_braid, map_one, mul_one,
        one_mul, tensorHom_braid, id_braid]
      apply (BraidGroup.cast (Nat.zero_add _)).injective
      rw [BraidGroup.juxt_zero_left, BraidGroup.cast_cast, BraidGroup.cast_rfl])
    (rightUnitor_naturality := fun f ↦ by
      ext
      rw [comp_braid, comp_braid, rightUnitor_hom_braid, rightUnitor_hom_braid, map_one,
        mul_one, one_mul, tensorHom_braid, id_braid]
      exact BraidGroup.juxt_zero_right f.braid 1)
    (pentagon := fun W X Y Z ↦ by
      ext
      simp)
    (triangle := fun X Y ↦ by
      ext
      simp)

/-! ## The braiding -/

/-- The braiding of two words: the block crossing, which passes the strands of `X` across the
strands of `Y`. -/
def braidingHom (X Y : ColoredBraid A) : X ⊗ Y ⟶ Y ⊗ X where
  braid := BraidGroup.crossing X.len Y.len
  len_eq := Nat.add_comm X.len Y.len
  color_eq i := by
    change Fin.append Y.color X.color (Fin.cast (Nat.add_comm X.len Y.len) i) =
      Fin.append X.color Y.color
        (BraidGroup.toPerm (X.len + Y.len) (BraidGroup.crossing X.len Y.len) i)
    have hlt : i.val < X.len + Y.len := i.isLt
    by_cases hi : i.val < Y.len
    · have h₁ : Fin.cast (Nat.add_comm X.len Y.len) i = Fin.castAdd X.len ⟨i.val, hi⟩ :=
        Fin.ext rfl
      have h₂ : BraidGroup.toPerm (X.len + Y.len) (BraidGroup.crossing X.len Y.len) i =
          Fin.natAdd X.len ⟨i.val, hi⟩ :=
        Fin.ext (by
          rw [BraidGroup.toPerm_crossing_apply]
          simp only [hi, ↓reduceIte]
          exact Nat.add_comm _ _)
      rw [h₁, h₂, Fin.append_left, Fin.append_right]
    · have hi' : i.val - Y.len < X.len := by omega
      have h₁ : Fin.cast (Nat.add_comm X.len Y.len) i =
          Fin.natAdd Y.len ⟨i.val - Y.len, hi'⟩ :=
        Fin.ext (by change i.val = Y.len + (i.val - Y.len); omega)
      have h₂ : BraidGroup.toPerm (X.len + Y.len) (BraidGroup.crossing X.len Y.len) i =
          Fin.castAdd Y.len ⟨i.val - Y.len, hi'⟩ :=
        Fin.ext (by
          rw [BraidGroup.toPerm_crossing_apply]
          simp only [hi, ↓reduceIte]
          rfl)
      rw [h₁, h₂, Fin.append_right, Fin.append_left]

@[simp]
theorem braidingHom_braid (X Y : ColoredBraid A) :
    (braidingHom X Y).braid = BraidGroup.crossing X.len Y.len :=
  rfl

/-- The colored braid category is braided: the braiding of two words is the block crossing.
Naturality and the two hexagons are `BraidGroup.crossing_naturality`,
`BraidGroup.crossing_add_right` and `BraidGroup.crossing_add_left`. -/
instance braidedCategory : BraidedCategory (ColoredBraid A) where
  braiding X Y :=
    { hom := braidingHom X Y
      inv := (braidingHom X Y).inv
      hom_inv_id := Groupoid.comp_inv (braidingHom X Y)
      inv_hom_id := Groupoid.inv_comp (braidingHom X Y) }
  braiding_naturality_right X {Y Z} f := by
    ext
    change BraidGroup.juxt 1 f.braid * BraidGroup.cast _ (BraidGroup.crossing X.len Z.len) =
      BraidGroup.crossing X.len Y.len * BraidGroup.cast _ (BraidGroup.juxt f.braid 1)
    rw [BraidGroup.cast_crossing rfl f.len_eq.symm]
    exact BraidGroup.crossing_naturality 1 f.braid
  braiding_naturality_left {X Y} f Z := by
    ext
    change BraidGroup.juxt f.braid 1 * BraidGroup.cast _ (BraidGroup.crossing Y.len Z.len) =
      BraidGroup.crossing X.len Z.len * BraidGroup.cast _ (BraidGroup.juxt 1 f.braid)
    rw [BraidGroup.cast_crossing f.len_eq.symm rfl]
    exact BraidGroup.crossing_naturality f.braid 1
  hexagon_forward X Y Z := by
    ext
    change (1 : BraidGroup (X.len + Y.len + Z.len)) *
        BraidGroup.cast _ (BraidGroup.crossing X.len (Y.len + Z.len) *
          BraidGroup.cast _ (1 : BraidGroup (Y.len + Z.len + X.len))) =
      BraidGroup.juxt (BraidGroup.crossing X.len Y.len) (1 : BraidGroup Z.len) *
        BraidGroup.cast _ ((1 : BraidGroup (Y.len + X.len + Z.len)) *
          BraidGroup.cast _
            (BraidGroup.juxt (1 : BraidGroup Y.len) (BraidGroup.crossing X.len Z.len)))
    rw [BraidGroup.crossing_add_right]
    simp only [map_one, map_mul, one_mul, mul_one, BraidGroup.cast_cast, BraidGroup.cast_rfl]
  hexagon_reverse X Y Z := by
    ext
    change (1 : BraidGroup (X.len + (Y.len + Z.len))) *
        BraidGroup.cast _ (BraidGroup.crossing (X.len + Y.len) Z.len *
          BraidGroup.cast _ (1 : BraidGroup (Z.len + (X.len + Y.len)))) =
      BraidGroup.juxt (1 : BraidGroup X.len) (BraidGroup.crossing Y.len Z.len) *
        BraidGroup.cast _ ((1 : BraidGroup (X.len + (Z.len + Y.len))) *
          BraidGroup.cast _
            (BraidGroup.juxt (BraidGroup.crossing X.len Z.len) (1 : BraidGroup Y.len)))
    rw [BraidGroup.crossing_add_left]
    simp only [map_one, map_mul, one_mul, mul_one, BraidGroup.cast_cast, BraidGroup.cast_rfl]

@[simp]
theorem braiding_hom_braid (X Y : ColoredBraid A) :
    (β_ X Y).hom.braid = BraidGroup.crossing X.len Y.len :=
  rfl

/-! ## Strictness -/

/-- Two words with the same letters are equal. -/
theorem ext_of_cast {X Y : ColoredBraid A} (h : X.len = Y.len)
    (hc : ∀ i : Fin X.len, Y.color (Fin.cast h i) = X.color i) : X = Y := by
  obtain ⟨m, c⟩ := X
  obtain ⟨n, d⟩ := Y
  obtain rfl : m = n := h
  congr 1
  funext i
  exact (hc i).symm

/-- A morphism given by an equality of words is an identity braid. -/
theorem eqToHom_braid {X Y : ColoredBraid A} (h : X = Y) : (eqToHom h).braid = 1 := by
  subst h
  rfl

/-- Concatenation of words is associative. -/
theorem tensorObj_assoc (X Y Z : ColoredBraid A) : (X ⊗ Y) ⊗ Z = X ⊗ (Y ⊗ Z) :=
  ext_of_cast (Nat.add_assoc X.len Y.len Z.len) fun i ↦
    (congrFun (Fin.append_assoc X.color Y.color Z.color) i).symm

/-- The empty word is a left unit for concatenation. -/
theorem tensorUnit_tensorObj (X : ColoredBraid A) : 𝟙_ (ColoredBraid A) ⊗ X = X :=
  ext_of_cast (Nat.zero_add X.len) fun i ↦ (congrFun (Fin.elim0_append X.color) i).symm

/-- The empty word is a right unit for concatenation. -/
theorem tensorObj_tensorUnit (X : ColoredBraid A) : X ⊗ 𝟙_ (ColoredBraid A) = X :=
  ext_of_cast (Nat.add_zero X.len) fun i ↦ (congrFun (Fin.append_elim0 X.color) i).symm

/-- The associator is an identity arrow. -/
theorem associator_hom_eq_eqToHom (X Y Z : ColoredBraid A) :
    (α_ X Y Z).hom = eqToHom (tensorObj_assoc X Y Z) := by
  ext
  rw [associator_hom_braid, eqToHom_braid]

/-- The left unitor is an identity arrow. -/
theorem leftUnitor_hom_eq_eqToHom (X : ColoredBraid A) :
    (λ_ X).hom = eqToHom (tensorUnit_tensorObj X) := by
  ext
  rw [leftUnitor_hom_braid, eqToHom_braid]

/-- The right unitor is an identity arrow. -/
theorem rightUnitor_hom_eq_eqToHom (X : ColoredBraid A) :
    (ρ_ X).hom = eqToHom (tensorObj_tensorUnit X) := by
  ext
  rw [rightUnitor_hom_braid, eqToHom_braid]

/-! ## Words as lists -/

/-- The letters of a word, as a list. -/
def toList (X : ColoredBraid A) : List A :=
  List.ofFn X.color

@[simp]
theorem length_toList (X : ColoredBraid A) : X.toList.length = X.len :=
  List.length_ofFn

/-- The word with the letters of a list. -/
def ofList (l : List A) : ColoredBraid A :=
  ⟨l.length, l.get⟩

/-- Words are lists of colors. -/
def equivList : ColoredBraid A ≃ List A where
  toFun := toList
  invFun := ofList
  left_inv X := ext_of_cast (List.length_ofFn (f := X.color)) fun i ↦
    (List.get_ofFn X.color i).symm
  right_inv l := List.ofFn_get l

/-- The tensor product of two words is the concatenation of their lists. -/
theorem toList_tensorObj (X Y : ColoredBraid A) : (X ⊗ Y).toList = X.toList ++ Y.toList :=
  List.ofFn_fin_append X.color Y.color

theorem toList_tensorUnit : (𝟙_ (ColoredBraid A)).toList = [] :=
  rfl

/-! ## Hom-sets -/

/-- There is no morphism between words of different lengths. -/
theorem isEmpty_hom_of_len_ne {X Y : ColoredBraid A} (h : X.len ≠ Y.len) : IsEmpty (X ⟶ Y) :=
  ⟨fun f ↦ h f.len_eq⟩

/-- There is a morphism from `X` to `Y` exactly when `Y` is a rearrangement of `X`: every
permutation is the permutation of a braid. -/
theorem nonempty_hom_iff {X Y : ColoredBraid A} :
    Nonempty (X ⟶ Y) ↔ ∃ (h : X.len = Y.len) (π : Equiv.Perm (Fin X.len)),
      ∀ i : Fin X.len, Y.color (Fin.cast h i) = X.color (π i) := by
  constructor
  · rintro ⟨f⟩
    exact ⟨f.len_eq, BraidGroup.toPerm X.len f.braid, f.color_eq⟩
  · rintro ⟨h, π, hπ⟩
    obtain ⟨b, rfl⟩ := BraidGroup.toPerm_surjective X.len π
    exact ⟨⟨b, h, hπ⟩⟩

/-- With at most one color, a morphism between words of the same length is any braid. -/
def homEquivOfSubsingleton [Subsingleton A] {X Y : ColoredBraid A} (h : X.len = Y.len) :
    (X ⟶ Y) ≃ BraidGroup X.len where
  toFun f := f.braid
  invFun b := ⟨b, h, fun _ ↦ Subsingleton.elim _ _⟩
  left_inv _ := hom_ext rfl
  right_inv _ := rfl

/-- With exactly one color, a word is its length. -/
def lenEquiv [Unique A] : ColoredBraid A ≃ ℕ where
  toFun X := X.len
  invFun n := ⟨n, fun _ ↦ default⟩
  left_inv _ := ext_of_cast rfl fun _ ↦ Subsingleton.elim _ _
  right_inv _ := rfl

/-- Composition of endomorphisms is the product of their braids, in diagrammatic order. -/
theorem comp_braid_of_end {X : ColoredBraid A} (f g : X ⟶ X) :
    (f ≫ g).braid = f.braid * g.braid := by
  rw [comp_braid, BraidGroup.cast_rfl]

/-- With at most one color, the endomorphisms of a word are the braid group. mathlib multiplies
endomorphisms in the order of composition of functions, as the source multiplies braids, and
`BraidGroup` multiplies in diagrammatic order, so the isomorphism is with the opposite group. -/
def endMulEquiv [Subsingleton A] (X : ColoredBraid A) : End X ≃* (BraidGroup X.len)ᵐᵒᵖ where
  toFun f := MulOpposite.op f.asHom.braid
  invFun b := End.of ⟨b.unop, rfl, fun _ ↦ Subsingleton.elim _ _⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' f g := by
    rw [End.mul_asHom, comp_braid_of_end, MulOpposite.op_mul]

/-! ## Words of one letter, and the conventions on two strands -/

/-- The word with the single letter `a`. -/
def of (a : A) : ColoredBraid A :=
  ⟨1, fun _ ↦ a⟩

theorem toList_of (a : A) : (of a).toList = [a] :=
  rfl

/-- The braiding of two letters is the generator of `B_2`. -/
theorem braiding_of_of_braid (a b : A) : (β_ (of a) (of b)).hom.braid = BraidGroup.σ₀ :=
  BraidGroup.crossing_one_one

/-- The word `(a, b)` reads `a` at position `0` and `b` at position `1`, and the braiding of the
two letters is a morphism from `(a, b)` to `(b, a)`. -/
theorem of_tensor_of_color (a b : A) :
    (of a ⊗ of b).color (⟨0, Nat.zero_lt_two⟩ : Fin 2) = a ∧
      (of a ⊗ of b).color (⟨1, Nat.one_lt_two⟩ : Fin 2) = b :=
  ⟨Fin.append_left (fun _ : Fin 1 ↦ a) (fun _ : Fin 1 ↦ b) 0,
    Fin.append_right (fun _ : Fin 1 ↦ a) (fun _ : Fin 1 ↦ b) 0⟩

/-- The permutation of the braiding of two letters exchanges the two positions. -/
theorem toPerm_braiding_of_of (a b : A) :
    BraidGroup.toPerm 2 (β_ (of a) (of b)).hom.braid =
      Equiv.swap ⟨0, Nat.zero_lt_two⟩ ⟨1, Nat.one_lt_two⟩ := by
  rw [braiding_of_of_braid, BraidGroup.toPerm_σ]
  rfl

/-- The braiding is not a symmetry: the double braiding of two letters is not the identity,
although its permutation is. -/
theorem braiding_comp_braiding_ne_id (a b : A) :
    (β_ (of a) (of b)).hom ≫ (β_ (of b) (of a)).hom ≠ 𝟙 (of a ⊗ of b) := by
  intro h
  have key := congrArg Hom.braid h
  change BraidGroup.crossing 1 1 * BraidGroup.cast (rfl : 1 + 1 = 1 + 1)
    (BraidGroup.crossing 1 1) = 1 at key
  rw [BraidGroup.cast_rfl] at key
  exact BraidGroup.crossing_one_one_mul_self_ne_one key

/-- Two occurrences of one color: the braiding is an endomorphism of the word `(a, a)` that is
not the identity. The word stays the same and the permutation does not
(`toPerm_braiding_of_of`). -/
theorem braiding_of_self_ne_id (a : A) : (β_ (of a) (of a)).hom ≠ 𝟙 (of a ⊗ of a) := by
  intro h
  have key := congrArg Hom.braid h
  rw [braiding_of_of_braid] at key
  exact BraidGroup.σ_ne_one _ key

/-- Two distinct colors: there is no morphism from the letter `a` to the letter `b`. -/
theorem isEmpty_hom_of_of {a b : A} (hab : a ≠ b) : IsEmpty (of a ⟶ of b) :=
  ⟨fun f ↦ hab (f.color_eq ⟨0, Nat.one_pos⟩).symm⟩

/-- Two distinct colors: the generator of `B_2` is not an endomorphism of the word `(a, b)`. It
is the braid of a morphism from `(a, b)` to `(b, a)` only. -/
theorem braid_ne_σ₀_of_ne {a b : A} (hab : a ≠ b) (f : of a ⊗ of b ⟶ of a ⊗ of b) :
    f.braid ≠ BraidGroup.σ₀ := by
  intro h
  have key : (of a ⊗ of b).color (⟨0, Nat.zero_lt_two⟩ : Fin 2) =
      (of a ⊗ of b).color (BraidGroup.toPerm 2 f.braid ⟨0, Nat.zero_lt_two⟩) :=
    f.color_eq ⟨0, Nat.zero_lt_two⟩
  have hperm : BraidGroup.toPerm 2 f.braid ⟨0, Nat.zero_lt_two⟩ = ⟨1, Nat.one_lt_two⟩ := by
    rw [h]
    exact BraidGroup.toPerm_σ_apply_left (n := 2) ⟨0, Nat.one_pos⟩
  rw [hperm] at key
  exact hab ((of_tensor_of_color a b).1.symm.trans (key.trans (of_tensor_of_color a b).2))

end ColoredBraid

/-! ## Axiom audit -/

/-- info: 'ProjectEpisteme.ColoredBraid.category' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms ColoredBraid.category

/-- info: 'ProjectEpisteme.ColoredBraid.monoidalCategory' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms ColoredBraid.monoidalCategory

/-- info: 'ProjectEpisteme.ColoredBraid.braidedCategory' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms ColoredBraid.braidedCategory

/-- info: 'ProjectEpisteme.ColoredBraid.braiding_comp_braiding_ne_id' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms ColoredBraid.braiding_comp_braiding_ne_id

end ProjectEpisteme
