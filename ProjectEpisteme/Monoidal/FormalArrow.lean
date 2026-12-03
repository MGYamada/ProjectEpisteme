/-
Copyright (c) 2026 Masahiko G. Yamada. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.CategoryTheory.Monoidal.Braided.Basic
public import Mathlib.CategoryTheory.Monoidal.Free.Basic

/-!
# Formal structural arrows of a braided monoidal category

Library layer of the Monoidal track, phase 2D of the design and Phase 4 of the Joyal–Street
roadmap (`docs/Project_Episteme_Joyal_Street_Coherence_Roadmap.md`, §2.4).

Source: A. Joyal and R. Street, "Braided monoidal categories", Macquarie Mathematics Report
860081 (1986), §4, p. 20. The source speaks of the diagrams "built up from `a`, `r`, `l`, `c`":
the associativity, the two unit isomorphisms and the braiding. This file gives those diagrams a
syntax. Ledger: `docs/ledger/js/JS86.md`, row JS86-S4-R03.

The formal objects over a type `A` of colors are the parenthesized tensor expressions of
mathlib's `CategoryTheory.FreeMonoidalCategory A`: a color, the unit, or a tensor product of two
expressions. mathlib's `FreeMonoidalCategory.Hom` has the formal arrows built from associators
and unitors. `FormalArrow` adds the braidings and their inverses.

## Construction

* `FormalArrow X Y` is the type of the formal arrows from `X` to `Y`: identities, associators,
  unitors, braidings, the inverses of these, composites, whiskerings and tensor products. It is
  syntax: no equation is imposed, and two formal arrows are equal only when they are built in
  the same way.
* `FormalArrow.interp F f` is the interpretation of `f` in a braided monoidal category `C` for
  a family `F : A → C`. The interpretation of a formal object is mathlib's
  `FreeMonoidalCategory.projectObj F`.
* `mapProjectObj G φ X : G.obj (projectObj F X) ⟶ projectObj F' X`, for an oplax monoidal
  functor `G` and morphisms `φ a : G.obj (F a) ⟶ F' a`, is built from the cotensorator and the
  counit of `G` along the expression `X`. It is an isomorphism when `G` is strong and every
  `φ a` is an isomorphism (`isIso_mapProjectObj`).
* `FormalArrow.map_interp_comp_mapProjectObj`: for a braided functor `G`, the image under `G`
  of the interpretation for `F` and the interpretation for `F'` form a commutative square with
  `mapProjectObj G φ`. The proof is an induction on the formal arrow. The associators and the
  unitors use the axioms of an oplax monoidal functor, the braiding uses that `G` is braided,
  and the tensor products use the naturality of the cotensorator.
* `FormalArrow.interp_eq_of_map_interp_eq`: for isomorphisms `e a : G.obj (F a) ≅ F' a`, two
  formal arrows with the same interpretation for `F` have the same interpretation for `F'`. Both
  directions of the coherence theorem of `Monoidal/BraidedCoherence.lean` are cases of it.

## Main declarations

* `FormalArrow`, `FormalArrow.interp`.
* `FormalArrow.ofHom`, `FormalArrow.interp_ofHom`: the formal arrows of mathlib's free monoidal
  category are the formal arrows without braidings, with the same interpretation.
* `mapProjectObj`, `isIso_mapProjectObj`.
* `FormalArrow.map_interp_comp_mapProjectObj`, `FormalArrow.interp_eq_of_map_interp_eq`.

## Size, choice and computability

`A : Type u`, and `FormalArrow X Y : Type u`. The categories `C : Type u₁` and `D : Type u₂`
have morphisms in `Type v₁` and `Type v₂`. No definition is marked `noncomputable`.
-/

@[expose] public section

namespace ProjectEpisteme

open CategoryTheory MonoidalCategory BraidedCategory
open FreeMonoidalCategory (projectObj)
open Functor.OplaxMonoidal

universe v₁ v₂ u₁ u₂ u

/-- The formal structural arrows of a braided monoidal category, between the parenthesized
tensor expressions over a type `A` of colors: identities, associators, left and right unitors,
braidings, the inverses of these, composites, whiskerings and tensor products. -/
inductive FormalArrow {A : Type u} : FreeMonoidalCategory A → FreeMonoidalCategory A → Type u
  /-- The identity of a formal object. -/
  | id (X : FreeMonoidalCategory A) : FormalArrow X X
  /-- The associator. -/
  | α_hom (X Y Z : FreeMonoidalCategory A) :
      FormalArrow ((X.tensor Y).tensor Z) (X.tensor (Y.tensor Z))
  /-- The inverse of the associator. -/
  | α_inv (X Y Z : FreeMonoidalCategory A) :
      FormalArrow (X.tensor (Y.tensor Z)) ((X.tensor Y).tensor Z)
  /-- The left unitor. -/
  | l_hom (X : FreeMonoidalCategory A) : FormalArrow (FreeMonoidalCategory.unit.tensor X) X
  /-- The inverse of the left unitor. -/
  | l_inv (X : FreeMonoidalCategory A) : FormalArrow X (FreeMonoidalCategory.unit.tensor X)
  /-- The right unitor. -/
  | ρ_hom (X : FreeMonoidalCategory A) : FormalArrow (X.tensor FreeMonoidalCategory.unit) X
  /-- The inverse of the right unitor. -/
  | ρ_inv (X : FreeMonoidalCategory A) : FormalArrow X (X.tensor FreeMonoidalCategory.unit)
  /-- The braiding. -/
  | β_hom (X Y : FreeMonoidalCategory A) : FormalArrow (X.tensor Y) (Y.tensor X)
  /-- The inverse of the braiding of `X` and `Y`. -/
  | β_inv (X Y : FreeMonoidalCategory A) : FormalArrow (Y.tensor X) (X.tensor Y)
  /-- The composite, in diagrammatic order. -/
  | comp {X Y Z : FreeMonoidalCategory A} (f : FormalArrow X Y) (g : FormalArrow Y Z) :
      FormalArrow X Z
  /-- The tensor product of a formal object and a formal arrow. -/
  | whiskerLeft (X : FreeMonoidalCategory A) {Y₁ Y₂ : FreeMonoidalCategory A}
      (f : FormalArrow Y₁ Y₂) : FormalArrow (X.tensor Y₁) (X.tensor Y₂)
  /-- The tensor product of a formal arrow and a formal object. -/
  | whiskerRight {X₁ X₂ : FreeMonoidalCategory A} (f : FormalArrow X₁ X₂)
      (Y : FreeMonoidalCategory A) : FormalArrow (X₁.tensor Y) (X₂.tensor Y)
  /-- The tensor product of two formal arrows. -/
  | tensor {W X Y Z : FreeMonoidalCategory A} (f : FormalArrow W Y) (g : FormalArrow X Z) :
      FormalArrow (W.tensor X) (Y.tensor Z)

@[inherit_doc] scoped infixr:10 " ⟶ᵇ " => FormalArrow

variable {A : Type u}

namespace FormalArrow

section Interpretation

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C] [BraidedCategory C]

/-- The interpretation of a formal arrow in a braided monoidal category `C`, for a family `F`
of objects of `C` indexed by the colors. -/
def interp (F : A → C) :
    ∀ {X Y : FreeMonoidalCategory A}, (X ⟶ᵇ Y) → (projectObj F X ⟶ projectObj F Y)
  | _, _, .id _ => 𝟙 _
  | _, _, .α_hom _ _ _ => (α_ _ _ _).hom
  | _, _, .α_inv _ _ _ => (α_ _ _ _).inv
  | _, _, .l_hom _ => (λ_ _).hom
  | _, _, .l_inv _ => (λ_ _).inv
  | _, _, .ρ_hom _ => (ρ_ _).hom
  | _, _, .ρ_inv _ => (ρ_ _).inv
  | _, _, .β_hom _ _ => (β_ _ _).hom
  | _, _, .β_inv _ _ => (β_ _ _).inv
  | _, _, .comp f g => interp F f ≫ interp F g
  | _, _, .whiskerLeft X f => projectObj F X ◁ interp F f
  | _, _, .whiskerRight f Y => interp F f ▷ projectObj F Y
  | _, _, .tensor f g => interp F f ⊗ₘ interp F g

variable (F : A → C)

@[simp]
theorem interp_id (X : FreeMonoidalCategory A) : (FormalArrow.id X).interp F = 𝟙 _ :=
  rfl

@[simp]
theorem interp_α_hom (X Y Z : FreeMonoidalCategory A) :
    (α_hom X Y Z).interp F = (α_ (projectObj F X) (projectObj F Y) (projectObj F Z)).hom :=
  rfl

@[simp]
theorem interp_α_inv (X Y Z : FreeMonoidalCategory A) :
    (α_inv X Y Z).interp F = (α_ (projectObj F X) (projectObj F Y) (projectObj F Z)).inv :=
  rfl

@[simp]
theorem interp_l_hom (X : FreeMonoidalCategory A) :
    (l_hom X).interp F = (λ_ (projectObj F X)).hom :=
  rfl

@[simp]
theorem interp_l_inv (X : FreeMonoidalCategory A) :
    (l_inv X).interp F = (λ_ (projectObj F X)).inv :=
  rfl

@[simp]
theorem interp_ρ_hom (X : FreeMonoidalCategory A) :
    (ρ_hom X).interp F = (ρ_ (projectObj F X)).hom :=
  rfl

@[simp]
theorem interp_ρ_inv (X : FreeMonoidalCategory A) :
    (ρ_inv X).interp F = (ρ_ (projectObj F X)).inv :=
  rfl

@[simp]
theorem interp_β_hom (X Y : FreeMonoidalCategory A) :
    (β_hom X Y).interp F = (β_ (projectObj F X) (projectObj F Y)).hom :=
  rfl

@[simp]
theorem interp_β_inv (X Y : FreeMonoidalCategory A) :
    (β_inv X Y).interp F = (β_ (projectObj F X) (projectObj F Y)).inv :=
  rfl

@[simp]
theorem interp_comp {X Y Z : FreeMonoidalCategory A} (f : X ⟶ᵇ Y) (g : Y ⟶ᵇ Z) :
    (f.comp g).interp F = f.interp F ≫ g.interp F :=
  rfl

@[simp]
theorem interp_whiskerLeft (X : FreeMonoidalCategory A) {Y₁ Y₂ : FreeMonoidalCategory A}
    (f : Y₁ ⟶ᵇ Y₂) : (f.whiskerLeft X).interp F = projectObj F X ◁ f.interp F :=
  rfl

@[simp]
theorem interp_whiskerRight {X₁ X₂ : FreeMonoidalCategory A} (f : X₁ ⟶ᵇ X₂)
    (Y : FreeMonoidalCategory A) : (f.whiskerRight Y).interp F = f.interp F ▷ projectObj F Y :=
  rfl

@[simp]
theorem interp_tensor {W X Y Z : FreeMonoidalCategory A} (f : W ⟶ᵇ Y) (g : X ⟶ᵇ Z) :
    (f.tensor g).interp F = f.interp F ⊗ₘ g.interp F :=
  rfl

/-! ### Formal arrows without braidings -/

/-- A formal arrow of mathlib's free monoidal category, built from associators and unitors, as
a formal arrow of a braided monoidal category. -/
def ofHom : ∀ {X Y : FreeMonoidalCategory A}, FreeMonoidalCategory.Hom X Y → (X ⟶ᵇ Y)
  | _, _, .id X => .id X
  | _, _, .α_hom X Y Z => .α_hom X Y Z
  | _, _, .α_inv X Y Z => .α_inv X Y Z
  | _, _, .l_hom X => .l_hom X
  | _, _, .l_inv X => .l_inv X
  | _, _, .ρ_hom X => .ρ_hom X
  | _, _, .ρ_inv X => .ρ_inv X
  | _, _, .comp f g => (ofHom f).comp (ofHom g)
  | _, _, .whiskerLeft X f => (ofHom f).whiskerLeft X
  | _, _, .whiskerRight f Y => (ofHom f).whiskerRight Y
  | _, _, .tensor f g => (ofHom f).tensor (ofHom g)

/-- The interpretation of a formal arrow without braidings is mathlib's interpretation of the
formal arrows of the free monoidal category. -/
theorem interp_ofHom {X Y : FreeMonoidalCategory A} (f : FreeMonoidalCategory.Hom X Y) :
    (ofHom f).interp F = FreeMonoidalCategory.projectMapAux F f := by
  induction f with
  | comp f g hf hg => exact congrArg₂ (· ≫ ·) hf hg
  | whiskerLeft X f hf => exact congrArg (projectObj F X ◁ ·) hf
  | whiskerRight f Y hf => exact congrArg (· ▷ projectObj F Y) hf
  | tensor f g hf hg => exact congrArg₂ (· ⊗ₘ ·) hf hg
  | _ => rfl

end Interpretation

end FormalArrow

/-! ## The comparison of the interpretations of a formal object -/

section Comparison

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C]
  {D : Type u₂} [Category.{v₂} D] [MonoidalCategory D]

/-- The comparison between the image under an oplax monoidal functor `G` of the interpretation
of a formal object for a family `F` and its interpretation for a family `F'`, for morphisms
`φ a : G.obj (F a) ⟶ F' a`. It is `φ a` at a color, the counit of `G` at the unit, and the
cotensorator of `G` followed by the tensor product of the comparisons at a tensor product. -/
def mapProjectObj (G : C ⥤ D) [G.OplaxMonoidal] {F : A → C} {F' : A → D}
    (φ : ∀ a, G.obj (F a) ⟶ F' a) :
    ∀ X : FreeMonoidalCategory A, G.obj (projectObj F X) ⟶ projectObj F' X
  | .of a => φ a
  | .unit => η G
  | .tensor X Y =>
      δ G (projectObj F X) (projectObj F Y) ≫ (mapProjectObj G φ X ⊗ₘ mapProjectObj G φ Y)

section Oplax

variable (G : C ⥤ D) [G.OplaxMonoidal] {F : A → C} {F' : A → D} (φ : ∀ a, G.obj (F a) ⟶ F' a)

@[simp]
theorem mapProjectObj_of (a : A) : mapProjectObj G φ (.of a) = φ a :=
  rfl

@[simp]
theorem mapProjectObj_unit : mapProjectObj G φ .unit = η G :=
  rfl

@[simp]
theorem mapProjectObj_tensor (X Y : FreeMonoidalCategory A) :
    mapProjectObj G φ (X.tensor Y) =
      δ G (projectObj F X) (projectObj F Y) ≫ (mapProjectObj G φ X ⊗ₘ mapProjectObj G φ Y) :=
  rfl

/-- The associativity of an oplax monoidal functor, with a morphism out of each factor. -/
theorem map_associator_comp_δ_tensorHom {X Y Z : C} {X' Y' Z' : D} (p : G.obj X ⟶ X')
    (q : G.obj Y ⟶ Y') (r : G.obj Z ⟶ Z') :
    G.map (α_ X Y Z).hom ≫ δ G X (Y ⊗ Z) ≫ (p ⊗ₘ (δ G Y Z ≫ (q ⊗ₘ r))) =
      (δ G (X ⊗ Y) Z ≫ ((δ G X Y ≫ (p ⊗ₘ q)) ⊗ₘ r)) ≫ (α_ X' Y' Z').hom := by
  rw [← whiskerLeft_comp_tensorHom, ← whiskerRight_comp_tensorHom, Category.assoc,
    Category.assoc, associator_naturality, associativity_assoc]

/-- The left unitality of an oplax monoidal functor, with a morphism out of the factor. -/
theorem map_leftUnitor_comp {X : C} {X' : D} (p : G.obj X ⟶ X') :
    G.map (λ_ X).hom ≫ p = (δ G (𝟙_ C) X ≫ (η G ⊗ₘ p)) ≫ (λ_ X').hom := by
  rw [tensorHom_def, Category.assoc, Category.assoc, leftUnitor_naturality,
    left_unitality_hom_assoc]

/-- The right unitality of an oplax monoidal functor, with a morphism out of the factor. -/
theorem map_rightUnitor_comp {X : C} {X' : D} (p : G.obj X ⟶ X') :
    G.map (ρ_ X).hom ≫ p = (δ G X (𝟙_ C) ≫ (p ⊗ₘ η G)) ≫ (ρ_ X').hom := by
  rw [tensorHom_def', Category.assoc, Category.assoc, rightUnitor_naturality,
    right_unitality_hom_assoc]

/-- The tensor product of two commutative squares, with the cotensorators of an oplax monoidal
functor. -/
theorem map_tensorHom_comp_δ_tensorHom {W X Y Z : C} {W' X' Y' Z' : D} {f : W ⟶ Y}
    {f' : W' ⟶ Y'} {g : X ⟶ Z} {g' : X' ⟶ Z'} {p : G.obj W ⟶ W'} {q : G.obj Y ⟶ Y'}
    {r : G.obj X ⟶ X'} {s : G.obj Z ⟶ Z'} (hf : G.map f ≫ q = p ≫ f')
    (hg : G.map g ≫ s = r ≫ g') :
    G.map (f ⊗ₘ g) ≫ δ G Y Z ≫ (q ⊗ₘ s) = (δ G W X ≫ (p ⊗ₘ r)) ≫ (f' ⊗ₘ g') := by
  rw [← δ_natural_assoc, tensorHom_comp_tensorHom, hf, hg, Category.assoc,
    tensorHom_comp_tensorHom]

/-- The comparison commutes with the associators. -/
theorem map_associator_comp_mapProjectObj (X Y Z : FreeMonoidalCategory A) :
    G.map (α_ (projectObj F X) (projectObj F Y) (projectObj F Z)).hom ≫
        mapProjectObj G φ (X.tensor (Y.tensor Z)) =
      mapProjectObj G φ ((X.tensor Y).tensor Z) ≫
        (α_ (projectObj F' X) (projectObj F' Y) (projectObj F' Z)).hom :=
  map_associator_comp_δ_tensorHom G _ _ _

/-- The comparison commutes with the left unitors. -/
theorem map_leftUnitor_comp_mapProjectObj (X : FreeMonoidalCategory A) :
    G.map (λ_ (projectObj F X)).hom ≫ mapProjectObj G φ X =
      mapProjectObj G φ (FreeMonoidalCategory.unit.tensor X) ≫ (λ_ (projectObj F' X)).hom :=
  map_leftUnitor_comp G _

/-- The comparison commutes with the right unitors. -/
theorem map_rightUnitor_comp_mapProjectObj (X : FreeMonoidalCategory A) :
    G.map (ρ_ (projectObj F X)).hom ≫ mapProjectObj G φ X =
      mapProjectObj G φ (X.tensor FreeMonoidalCategory.unit) ≫ (ρ_ (projectObj F' X)).hom :=
  map_rightUnitor_comp G _

/-- The comparison commutes with the tensor product of two commutative squares. -/
theorem map_tensorHom_comp_mapProjectObj {W X Y Z : FreeMonoidalCategory A}
    {f : projectObj F W ⟶ projectObj F Y} {f' : projectObj F' W ⟶ projectObj F' Y}
    {g : projectObj F X ⟶ projectObj F Z} {g' : projectObj F' X ⟶ projectObj F' Z}
    (hf : G.map f ≫ mapProjectObj G φ Y = mapProjectObj G φ W ≫ f')
    (hg : G.map g ≫ mapProjectObj G φ Z = mapProjectObj G φ X ≫ g') :
    G.map (f ⊗ₘ g) ≫ mapProjectObj G φ (Y.tensor Z) =
      mapProjectObj G φ (W.tensor X) ≫ (f' ⊗ₘ g') :=
  map_tensorHom_comp_δ_tensorHom G hf hg

end Oplax

/-- The comparison is an isomorphism when the functor is strong monoidal and the morphisms at
the colors are isomorphisms. -/
theorem isIso_mapProjectObj (G : C ⥤ D) [G.Monoidal] {F : A → C} {F' : A → D}
    (φ : ∀ a, G.obj (F a) ⟶ F' a) [∀ a, IsIso (φ a)] :
    ∀ X : FreeMonoidalCategory A, IsIso (mapProjectObj G φ X)
  | .of a => inferInstanceAs (IsIso (φ a))
  | .unit => inferInstanceAs (IsIso (η G))
  | .tensor X Y => by
      have := isIso_mapProjectObj G φ X
      have := isIso_mapProjectObj G φ Y
      exact inferInstanceAs (IsIso (δ G (projectObj F X) (projectObj F Y) ≫
        (mapProjectObj G φ X ⊗ₘ mapProjectObj G φ Y)))

end Comparison

/-! ## Braided functors commute with the interpretation -/

section Square

variable {D : Type u₂} [Category.{v₂} D]

/-- In a commutative square whose horizontal arrows are isomorphisms, the square of the inverses
commutes. -/
theorem inv_comp_eq_comp_inv_of_hom_comp_eq {W X Y Z : D} (a : W ≅ X) (b : Y ≅ Z) {p : W ⟶ Y}
    {q : X ⟶ Z} (h : a.hom ≫ q = p ≫ b.hom) : a.inv ≫ p = q ≫ b.inv := by
  rw [Iso.inv_comp_eq, ← Category.assoc, Iso.eq_comp_inv, h]

end Square

section Braided

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C] [BraidedCategory C]
  {D : Type u₂} [Category.{v₂} D] [MonoidalCategory D] [BraidedCategory D]
  (G : C ⥤ D) [G.Braided]

/-- A braided functor commutes with the braidings, with a morphism out of each factor. -/
theorem map_braiding_comp_δ_tensorHom {X Y : C} {X' Y' : D} (p : G.obj X ⟶ X')
    (q : G.obj Y ⟶ Y') :
    G.map (β_ X Y).hom ≫ δ G Y X ≫ (q ⊗ₘ p) = (δ G X Y ≫ (p ⊗ₘ q)) ≫ (β_ X' Y').hom := by
  rw [Functor.map_braiding, Category.assoc, Category.assoc, Category.assoc,
    Functor.Monoidal.μ_δ_assoc, braiding_naturality]

end Braided

namespace FormalArrow

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C] [BraidedCategory C]
  {D : Type u₂} [Category.{v₂} D] [MonoidalCategory D] [BraidedCategory D]
  (G : C ⥤ D) [G.Braided] {F : A → C} {F' : A → D} (φ : ∀ a, G.obj (F a) ⟶ F' a)

/-- The comparison commutes with the braidings. -/
theorem map_braiding_comp_mapProjectObj (X Y : FreeMonoidalCategory A) :
    G.map (β_ (projectObj F X) (projectObj F Y)).hom ≫ mapProjectObj G φ (Y.tensor X) =
      mapProjectObj G φ (X.tensor Y) ≫ (β_ (projectObj F' X) (projectObj F' Y)).hom :=
  map_braiding_comp_δ_tensorHom G _ _

/-- A braided functor `G` commutes with the interpretation of the formal arrows: for morphisms
`φ a : G.obj (F a) ⟶ F' a`, the image under `G` of the interpretation of a formal arrow for the
family `F` and its interpretation for the family `F'` form a commutative square with the
comparisons `mapProjectObj G φ`. -/
theorem map_interp_comp_mapProjectObj {X Y : FreeMonoidalCategory A} (f : X ⟶ᵇ Y) :
    G.map (f.interp F) ≫ mapProjectObj G φ Y = mapProjectObj G φ X ≫ f.interp F' := by
  induction f with
  | id X => rw [interp_id, interp_id, G.map_id, Category.id_comp, Category.comp_id]
  | α_hom X Y Z => exact map_associator_comp_mapProjectObj G φ X Y Z
  | α_inv X Y Z =>
    exact inv_comp_eq_comp_inv_of_hom_comp_eq (G.mapIso (α_ _ _ _)) (α_ _ _ _)
      (map_associator_comp_mapProjectObj G φ X Y Z)
  | l_hom X => exact map_leftUnitor_comp_mapProjectObj G φ X
  | l_inv X =>
    exact inv_comp_eq_comp_inv_of_hom_comp_eq (G.mapIso (λ_ _)) (λ_ _)
      (map_leftUnitor_comp_mapProjectObj G φ X)
  | ρ_hom X => exact map_rightUnitor_comp_mapProjectObj G φ X
  | ρ_inv X =>
    exact inv_comp_eq_comp_inv_of_hom_comp_eq (G.mapIso (ρ_ _)) (ρ_ _)
      (map_rightUnitor_comp_mapProjectObj G φ X)
  | β_hom X Y => exact map_braiding_comp_mapProjectObj G φ X Y
  | β_inv X Y =>
    exact inv_comp_eq_comp_inv_of_hom_comp_eq (G.mapIso (β_ _ _)) (β_ _ _)
      (map_braiding_comp_mapProjectObj G φ X Y)
  | comp f g hf hg =>
    rw [interp_comp, interp_comp, G.map_comp, Category.assoc, hg, reassoc_of% hf]
  | whiskerLeft X f hf =>
    rw [interp_whiskerLeft, interp_whiskerLeft, ← id_tensorHom, ← id_tensorHom]
    refine map_tensorHom_comp_mapProjectObj G φ ?_ hf
    rw [G.map_id, Category.id_comp, Category.comp_id]
  | whiskerRight f Y hf =>
    rw [interp_whiskerRight, interp_whiskerRight, ← tensorHom_id, ← tensorHom_id]
    refine map_tensorHom_comp_mapProjectObj G φ hf ?_
    rw [G.map_id, Category.id_comp, Category.comp_id]
  | tensor f g hf hg => exact map_tensorHom_comp_mapProjectObj G φ hf hg

/-- Two formal arrows with the same interpretation for a family `F` have the same
interpretation for a family `F'`, when a braided functor `G` and isomorphisms
`e a : G.obj (F a) ≅ F' a` relate the two families. It is enough that the images under `G` of
the interpretations for `F` are equal. -/
theorem interp_eq_of_map_interp_eq (e : ∀ a, G.obj (F a) ≅ F' a) {X Y : FreeMonoidalCategory A}
    {f g : X ⟶ᵇ Y} (h : G.map (f.interp F) = G.map (g.interp F)) :
    f.interp F' = g.interp F' := by
  have := isIso_mapProjectObj G (fun a ↦ (e a).hom) X
  rw [← cancel_epi (mapProjectObj G (fun a ↦ (e a).hom) X),
    ← map_interp_comp_mapProjectObj G (fun a ↦ (e a).hom) f,
    ← map_interp_comp_mapProjectObj G (fun a ↦ (e a).hom) g, h]

end FormalArrow

/-! ## Axiom audit -/

/-- info: 'ProjectEpisteme.FormalArrow.map_interp_comp_mapProjectObj' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms FormalArrow.map_interp_comp_mapProjectObj

end ProjectEpisteme
