/-
Copyright (c) 2026 Masahiko G. Yamada. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.CategoryTheory.ObjectProperty.FullSubcategory
public import Mathlib.CategoryTheory.Widesubcategory

/-!
# Subcategories

Library layer of the Category track. mathlib has full subcategories
(`ObjectProperty.FullSubcategory`) and wide subcategories (`WideSubcategory`) but no general
subcategory, which restricts both objects and morphisms. Here a subcategory of `D` is given by a
property `P` of objects and a multiplicative property `W` of morphisms: `Subcategory P W` has the
objects of `D` satisfying `P` and the morphisms of `D` between them satisfying `W`, with the
composition and identities of `D`. It is mathlib's `InducedWideCategory` over the full
subcategory of `P`.

A `W` that contains every identity loses no generality: the identities of objects outside `P` are
not morphisms of the subcategory. This is a candidate for upstreaming.
-/

@[expose] public section

namespace CategoryTheory

universe v u

variable {D : Type u} [Category.{v} D]

/-- The subcategory of `D` whose objects are those satisfying `P` and whose morphisms are those
of `D` satisfying `W`, with the composition and identities of `D`. -/
abbrev Subcategory (P : ObjectProperty D) (W : MorphismProperty D) [W.IsMultiplicative] :=
  InducedWideCategory D (ObjectProperty.FullSubcategory.obj (P := P)) W

namespace Subcategory

/-- The inclusion functor of a subcategory: the identity on objects and on morphisms. -/
abbrev ι (P : ObjectProperty D) (W : MorphismProperty D) [W.IsMultiplicative] :
    Subcategory P W ⥤ D :=
  wideInducedFunctor _ W

/-- The object `a` of `D`, which satisfies `P`, as an object of the subcategory. -/
abbrev mk {P : ObjectProperty D} {W : MorphismProperty D} [W.IsMultiplicative] (a : D)
    (ha : P a) : Subcategory P W :=
  (ObjectProperty.FullSubcategory.mk a ha : P.FullSubcategory)

variable (P : ObjectProperty D) (W : MorphismProperty D) [W.IsMultiplicative]

lemma ι_obj_injective : Function.Injective (ι P W).obj :=
  fun _ _ h ↦ ObjectProperty.FullSubcategory.ext h

lemma range_ι_obj : Set.range (ι P W).obj = {x | P x} := by
  ext x
  exact ⟨fun ⟨a, ha⟩ ↦ ha ▸ a.2, fun hx ↦ ⟨mk x hx, rfl⟩⟩

lemma ι_map_mem {a b : Subcategory P W} (f : a ⟶ b) : W ((ι P W).map f) :=
  f.2

lemma exists_ι_map_eq (a b : Subcategory P W) (g : (ι P W).obj a ⟶ (ι P W).obj b) (hg : W g) :
    ∃ f : a ⟶ b, (ι P W).map f = g :=
  ⟨⟨g, hg⟩, rfl⟩

/-- The inclusion of a subcategory is full exactly when `W` contains every morphism of `D`
between objects satisfying `P`. -/
lemma full_ι_iff : (ι P W).Full ↔ ∀ (a b : D), P a → P b → ∀ g : a ⟶ b, W g := by
  constructor
  · intro _ a b ha hb g
    obtain ⟨f, hf⟩ := (ι P W).map_surjective (X := mk (W := W) a ha) (Y := mk (W := W) b hb) g
    exact hf ▸ f.2
  · intro h
    exact ⟨fun {a b} g ↦ ⟨⟨g, h a.1 b.1 a.2 b.2 g⟩, rfl⟩⟩

/-- The inclusion of a subcategory into a larger subcategory of the same category. -/
abbrev incl {P P' : ObjectProperty D} {W W' : MorphismProperty D} [W.IsMultiplicative]
    [W'.IsMultiplicative] (hP : P ≤ P') (hW : W ≤ W') : Subcategory P W ⥤ Subcategory P' W' where
  obj a := (⟨a.1, hP _ a.2⟩ : P'.FullSubcategory)
  map f := ⟨f.1, hW _ f.2⟩

variable {P W} {P' : ObjectProperty D} {W' : MorphismProperty D} [W'.IsMultiplicative]

lemma incl_obj_injective (hP : P ≤ P') (hW : W ≤ W') : Function.Injective (incl hP hW).obj :=
  fun _ _ h ↦ ObjectProperty.FullSubcategory.ext (congrArg (fun x : Subcategory P' W' ↦ x.obj) h)

instance faithful_incl (hP : P ≤ P') (hW : W ≤ W') : (incl hP hW).Faithful :=
  ⟨fun {_ _} _ _ h ↦ by
    have h' := congrArg InducedWideCategory.Hom.hom h
    exact InducedWideCategory.Hom.ext h'⟩

lemma incl_comp_ι (hP : P ≤ P') (hW : W ≤ W') : incl hP hW ⋙ ι P' W' = ι P W :=
  rfl

end Subcategory

end CategoryTheory
