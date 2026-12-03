/-
Copyright (c) 2026 Masahiko G. Yamada. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.CategoryTheory.Monoidal.Braided.Basic

/-!
# The category of braided strong monoidal functors

Library layer of the Monoidal track, phase 2D of the design and Phase 3 of the Joyal–Street
roadmap (`docs/Project_Episteme_Joyal_Street_Coherence_Roadmap.md`, §2.3).

Source: A. Joyal and R. Street, "Braided monoidal categories", Macquarie Mathematics Report
860081 (1986), §3, pp. 12 and 15. The source calls a monoidal functor strong when its
tensorator and its unit are invertible, calls a monoidal functor between braided monoidal
categories braided when it commutes with the braidings, and writes `BMC` for the 2-category of
braided monoidal categories, braided strong monoidal functors and monoidal natural
transformations. `BraidedFunctor C D` is the category `BMC(C, D)` of that 2-category. Ledger:
`docs/ledger/js/JS86.md`, rows JS86-S3-D01 and JS86-S3-D02.

mathlib has the class `CategoryTheory.Functor.Braided` on a functor, which extends
`Functor.Monoidal` (strong) and `Functor.LaxBraided`, and the bundled category
`CategoryTheory.LaxBraidedFunctor` of lax braided functors with monoidal natural
transformations. This file bundles the strong ones.

## Main declarations

* `BraidedFunctor C D`: a functor with an instance of `Functor.Braided`.
* `BraidedFunctor.Hom` and `BraidedFunctor.category`: a morphism is a natural transformation
  with mathlib's `NatTrans.IsMonoidal`.
* `BraidedFunctor.homMk`, `BraidedFunctor.isoMk`.
* `BraidedFunctor.toLaxBraidedFunctor` and `BraidedFunctor.fullyFaithfulToLaxBraidedFunctor`:
  the braided strong monoidal functors are a full subcategory of mathlib's lax braided
  functors.

## Size, choice and computability

For `C : Type u₁` with morphisms in `Type v₁` and `D : Type u₂` with morphisms in `Type v₂`,
`BraidedFunctor C D : Type (max v₁ v₂ u₁ u₂)` and its morphisms are in `Type (max u₁ v₂)`, as
for functors. No definition is marked `noncomputable`.
-/

@[expose] public section

namespace ProjectEpisteme

open CategoryTheory MonoidalCategory

universe v₁ v₂ u₁ u₂

variable (C : Type u₁) [Category.{v₁} C] [MonoidalCategory C] [BraidedCategory C]
  (D : Type u₂) [Category.{v₂} D] [MonoidalCategory D] [BraidedCategory D]

/-- A braided strong monoidal functor between braided monoidal categories, as a bundled
structure: a functor with mathlib's class `CategoryTheory.Functor.Braided`. -/
structure BraidedFunctor extends C ⥤ D where
  /-- The functor is strong monoidal and commutes with the braidings. -/
  braided : toFunctor.Braided := by infer_instance

namespace BraidedFunctor

variable {C D}

attribute [instance] braided

/-- The bundled braided functor of a functor with the class `Functor.Braided`. It is reducible,
so that instances about `F` apply to `(of F).toFunctor`. -/
abbrev of (F : C ⥤ D) [F.Braided] : BraidedFunctor C D where
  toFunctor := F

@[simp]
theorem of_toFunctor (F : C ⥤ D) [F.Braided] : (of F).toFunctor = F :=
  rfl

/-- A morphism of braided functors is a monoidal natural transformation. -/
@[ext]
structure Hom (F G : BraidedFunctor C D) where
  /-- The natural transformation between the underlying functors. -/
  hom : F.toFunctor ⟶ G.toFunctor
  /-- The natural transformation is monoidal. -/
  isMonoidal : NatTrans.IsMonoidal hom := by infer_instance

attribute [instance] Hom.isMonoidal

/-- The category of braided strong monoidal functors and monoidal natural transformations. -/
instance category : Category (BraidedFunctor C D) where
  Hom := Hom
  id F := ⟨𝟙 F.toFunctor, inferInstance⟩
  comp α β := ⟨α.hom ≫ β.hom, inferInstance⟩

@[simp]
theorem id_hom (F : BraidedFunctor C D) : Hom.hom (𝟙 F) = 𝟙 F.toFunctor :=
  rfl

@[reassoc (attr := simp)]
theorem comp_hom {F G H : BraidedFunctor C D} (α : F ⟶ G) (β : G ⟶ H) :
    (α ≫ β).hom = α.hom ≫ β.hom :=
  rfl

@[ext]
theorem hom_ext {F G : BraidedFunctor C D} {α β : F ⟶ G} (h : α.hom = β.hom) : α = β :=
  Hom.ext h

/-- The morphism of braided functors of a monoidal natural transformation. -/
@[simps]
def homMk {F G : BraidedFunctor C D} (f : F.toFunctor ⟶ G.toFunctor) [NatTrans.IsMonoidal f] :
    F ⟶ G :=
  ⟨f, inferInstance⟩

/-- The isomorphism of braided functors of a monoidal natural isomorphism. -/
@[simps]
def isoMk {F G : BraidedFunctor C D} (e : F.toFunctor ≅ G.toFunctor)
    [NatTrans.IsMonoidal e.hom] : F ≅ G where
  hom := homMk e.hom
  inv := homMk e.inv
  hom_inv_id := hom_ext e.hom_inv_id
  inv_hom_id := hom_ext e.inv_hom_id

/-- The functor to mathlib's category of lax braided functors that keeps the functor and the
natural transformations. -/
def toLaxBraidedFunctor : BraidedFunctor C D ⥤ LaxBraidedFunctor C D where
  obj F := LaxBraidedFunctor.of F.toFunctor
  map α := ⟨⟨α.hom, α.isMonoidal⟩⟩

/-- The braided strong monoidal functors form a full subcategory of the lax braided functors:
the functor `toLaxBraidedFunctor` is fully faithful. -/
def fullyFaithfulToLaxBraidedFunctor :
    (toLaxBraidedFunctor (C := C) (D := D)).FullyFaithful where
  preimage f := ⟨f.hom.hom, f.hom.isMonoidal⟩
  map_preimage _ := rfl
  preimage_map _ := rfl

end BraidedFunctor

/-! ## Axiom audit -/

/-- info: 'ProjectEpisteme.BraidedFunctor.category' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms BraidedFunctor.category

end ProjectEpisteme
