/-
Copyright (c) 2026 Masahiko G. Yamada. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.CategoryTheory.Comma.Over.Basic
public import Mathlib.CategoryTheory.IsoCat

/-!
# The slice over `a` is isomorphic to `F ↓ F a` for a fully faithful `F`

Library layer of the Category track. For a functor `F : C ⥤ D` and an object `a : C`,
`Over.toCostructuredArrow F a : Over a ⥤ CostructuredArrow F (F.obj a)` applies `F` to the arrows
into `a`. It is mathlib's `CostructuredArrow.post (𝟭 C) F a` with `F` in place of `𝟭 C ⋙ F`.
mathlib shows that `post` is an equivalence when `F` is fully faithful. Here the functor is also
bijective on objects, so it is an isomorphism of categories, `Over.costructuredArrowIsoCat`. For
the Yoneda embedding this is `C/a ≅ y ↓ y(a)`. This is a candidate for upstreaming.
-/

@[expose] public section

namespace CategoryTheory

universe v₁ v₂ u₁ u₂

variable {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D]

namespace Over

/-- The functor `Over a ⥤ CostructuredArrow F (F.obj a)` that sends `f : x ⟶ a` to
`F.map f : F.obj x ⟶ F.obj a`, and a morphism over `a` to itself. -/
@[simps!]
def toCostructuredArrow (F : C ⥤ D) (a : C) : Over a ⥤ CostructuredArrow F (F.obj a) :=
  (Over.forget a).toCostructuredArrow F (F.obj a) (fun f ↦ F.map f.hom)
    (fun g ↦ by simp [← F.map_comp])

instance faithful_toCostructuredArrow (F : C ⥤ D) (a : C) :
    (toCostructuredArrow F a).Faithful where
  map_injective h := Over.OverMorphism.ext (congrArg CommaMorphism.left h :)

instance full_toCostructuredArrow (F : C ⥤ D) [F.Faithful] (a : C) :
    (toCostructuredArrow F a).Full where
  map_surjective φ :=
    ⟨Over.homMk φ.left (F.map_injective ((F.map_comp _ _).trans (CostructuredArrow.w φ))), by
      ext
      rfl⟩

/-- For a fully faithful `F`, the functor `Over.toCostructuredArrow F a` is an isomorphism of
categories. It is injective on objects since `F` is faithful on the arrows into `a`, and
surjective on objects since `F` is full. -/
instance isIso_toCostructuredArrow (F : C ⥤ D) [F.Full] [F.Faithful] (a : C) :
    (toCostructuredArrow F a).IsIso where
  bijective_obj := by
    refine ⟨fun X Y h ↦ ?_, fun Z ↦ ⟨Over.mk (F.preimage Z.hom), ?_⟩⟩
    · obtain ⟨x, ⟨⟨⟩⟩, f⟩ := X
      obtain ⟨y, ⟨⟨⟩⟩, g⟩ := Y
      obtain rfl : x = y := congrArg Comma.left h
      obtain rfl : f = g := F.map_injective (eq_of_heq (congr_arg_heq Comma.hom h))
      rfl
    · exact (congrArg CostructuredArrow.mk (F.map_preimage Z.hom)).trans
        (CostructuredArrow.eq_mk Z).symm

/-- For a fully faithful `F`, the slice category over `a` is isomorphic to `F ↓ F a`. The
isomorphism is `Over.toCostructuredArrow F a`. -/
noncomputable def costructuredArrowIsoCat (F : C ⥤ D) [F.Full] [F.Faithful] (a : C) :
    IsoCat (Over a) (CostructuredArrow F (F.obj a)) :=
  (toCostructuredArrow F a).asIsomorphism

@[simp]
lemma costructuredArrowIsoCat_functor (F : C ⥤ D) [F.Full] [F.Faithful] (a : C) :
    (costructuredArrowIsoCat F a).functor = toCostructuredArrow F a :=
  rfl

end Over

end CategoryTheory
