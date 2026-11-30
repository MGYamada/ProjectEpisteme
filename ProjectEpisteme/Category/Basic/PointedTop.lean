/-
Copyright (c) 2026 Masahiko G. Yamada. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.CategoryTheory.Comma.Over.Basic
public import Mathlib.CategoryTheory.IsoCat
public import Mathlib.Topology.Category.TopCat.Basic

/-!
# The category of pointed topological spaces

Library layer of the Category track. mathlib has the category `Pointed` of pointed types but no
category of pointed topological spaces. `PointedTopCat` has as objects a topological space with
a chosen point, and as morphisms the continuous maps that preserve the points.

`PointedTopCat.fromUnder` identifies the coslice category `1/Top` (mathlib's
`Under (TopCat.of PUnit)`) with `PointedTopCat`; it is an isomorphism of categories. This is a
candidate for upstreaming.
-/

@[expose] public section

namespace CategoryTheory

universe u

open Topology

/-- The category of pointed topological spaces: a topological space with a chosen point. -/
structure PointedTopCat : Type (u + 1) where
  /-- The underlying topological space. -/
  carrier : TopCat.{u}
  /-- The base point. -/
  point : carrier

namespace PointedTopCat

instance : CoeSort PointedTopCat.{u} (Type u) :=
  ⟨fun X ↦ X.carrier⟩

/-- A morphism of pointed spaces: a continuous map that sends the base point to the base point. -/
@[ext]
structure Hom (X Y : PointedTopCat.{u}) : Type u where
  /-- The underlying continuous map. -/
  hom : X.carrier ⟶ Y.carrier
  /-- The map preserves the base points. -/
  map_point : hom X.point = Y.point

instance largeCategory : LargeCategory PointedTopCat.{u} where
  Hom := Hom
  id X := ⟨𝟙 X.carrier, rfl⟩
  comp f g := ⟨f.hom ≫ g.hom, by
    rw [TopCat.comp_app, f.map_point, g.map_point]⟩

@[ext]
lemma hom_ext {X Y : PointedTopCat.{u}} {f g : X ⟶ Y} (h : f.hom = g.hom) : f = g :=
  Hom.ext h

@[simp]
lemma id_hom (X : PointedTopCat.{u}) : (𝟙 X : X ⟶ X).hom = 𝟙 X.carrier :=
  rfl

@[simp]
lemma comp_hom {X Y Z : PointedTopCat.{u}} (f : X ⟶ Y) (g : Y ⟶ Z) :
    (f ≫ g).hom = f.hom ≫ g.hom :=
  rfl

/-- The constant map from the one-point space to `X`, with value `x`. -/
def pointMap (X : TopCat.{u}) (x : X) : TopCat.of PUnit.{u + 1} ⟶ X :=
  TopCat.ofHom ⟨fun _ ↦ x, continuous_const⟩

/-- A map `1 → X` of spaces is the constant map at its value. -/
lemma pointMap_apply_unit {X : TopCat.{u}} (f : TopCat.of PUnit.{u + 1} ⟶ X) :
    pointMap X (f PUnit.unit) = f := by
  ext ⟨⟩
  rfl

/-- The functor `1/Top → Top∗`: a map `x : 1 → X` goes to the pointed space `⟨X, x(∗)⟩`, and a
morphism of `1/Top` to its underlying continuous map. -/
@[simps]
def fromUnder : Under (TopCat.of PUnit.{u + 1}) ⥤ PointedTopCat.{u} where
  obj X := ⟨X.right, X.hom PUnit.unit⟩
  map {X Y} f := ⟨f.right, by
    change (X.hom ≫ f.right) PUnit.unit = Y.hom PUnit.unit
    rw [Under.w f]⟩

/-- The functor `Top∗ → 1/Top`: a pointed space `⟨X, x⟩` goes to the constant map `1 → X` at
`x`. -/
@[simps]
def toUnder : PointedTopCat.{u} ⥤ Under (TopCat.of PUnit.{u + 1}) where
  obj X := Under.mk (pointMap X.carrier X.point)
  map {X Y} f := Under.homMk f.hom (by
    ext ⟨⟩
    exact f.map_point)

/-- `toUnder` undoes `fromUnder` on objects. -/
lemma toUnder_obj_fromUnder_obj (X : Under (TopCat.of PUnit.{u + 1})) :
    toUnder.obj (fromUnder.obj X) = X := by
  change Under.mk (pointMap X.right (X.hom PUnit.unit)) = X
  rw [pointMap_apply_unit]
  exact (StructuredArrow.eq_mk X).symm

/-- `fromUnder : 1/Top → Top∗` is an isomorphism of categories: it is bijective on objects
(with inverse `toUnder`), full and faithful. -/
instance isIso_fromUnder : (fromUnder.{u}).IsIso where
  faithful := ⟨fun {_ _} f g h ↦ Under.UnderMorphism.ext (congrArg Hom.hom h)⟩
  full := ⟨fun {X Y} f ↦ ⟨Under.homMk f.hom (by
    ext ⟨⟩
    exact f.map_point), rfl⟩⟩
  bijective_obj := Function.bijective_iff_has_inverse.mpr
    ⟨toUnder.obj, toUnder_obj_fromUnder_obj, fun _ ↦ rfl⟩

/-- `1/Top` is isomorphic to the category of pointed spaces. -/
noncomputable def underPUnitIsoCat : IsoCat (Under (TopCat.of PUnit.{u + 1})) PointedTopCat.{u} :=
  fromUnder.asIsomorphism

end PointedTopCat

end CategoryTheory
