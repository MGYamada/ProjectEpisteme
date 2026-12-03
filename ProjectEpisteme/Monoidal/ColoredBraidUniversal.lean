/-
Copyright (c) 2026 Masahiko G. Yamada. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.CategoryTheory.PUnit
public import ProjectEpisteme.Monoidal.BraidedFunctor
public import ProjectEpisteme.Monoidal.InterpretationTransformation

/-!
# The universal property of the colored braid category

Library layer of the Monoidal track, phase 2D of the design and Phase 3 of the Joyal–Street
roadmap (`docs/Project_Episteme_Joyal_Street_Coherence_Roadmap.md`, §2.3).

Source: A. Joyal and R. Street, "Braided monoidal categories", Macquarie Mathematics Report
860081 (1986), §4, Theorem 4, p. 17: for each braided monoidal category `V`, evaluation at
`1 ∈ 𝔹` is an equivalence of categories `BMC(𝔹, V) ≃ V₀`. Ledger: `docs/ledger/js/JS86.md`, row
JS86-S4-04. The second sentence of the theorem, on strict monoidal categories, is row
JS86-S4-R04 and is not formalized.

For a type `A` of colors and a braided monoidal category `C`, this file proves that the
restriction of braided functors `ColoredBraid A ⥤ C` to the one-letter words is an equivalence
of categories with the families `A → C` (`ColoredBraid.restrictEquivalence`). The source's
theorem is the case of one color (`ColoredBraid.evalEquivalence`).

## Construction

* `interpFunctor A C : (A → C) ⥤ BraidedFunctor (ColoredBraid A) C` sends a family to its
  interpretation and a family of morphisms to `interpNatTrans`.
* `restrictOf A C : BraidedFunctor (ColoredBraid A) C ⥤ (A → C)` sends a braided functor to its
  values on the one-letter words and a monoidal natural transformation to its components there.
* `interpRestrictIso`: the interpretation of `F` has the value `F a ⊗ 𝟙_ C` at the word of the
  letter `a`, and the right unitor identifies it with `F a`, naturally in `F`.
* `restrictInterpIso`: a braided functor `G` is isomorphic to the interpretation of its values
  on the letters by `isoInterp G`, naturally in `G`.
* `CategoryTheory.Equivalence.mk` makes an equivalence from the two functors and the two
  isomorphisms. It replaces the first isomorphism by one that satisfies the triangle identity
  with the second.

## Main declarations

* `ColoredBraid.interpFunctor`, `ColoredBraid.restrictOf`.
* `ColoredBraid.interpRestrictIso`, `ColoredBraid.restrictInterpIso`.
* `ColoredBraid.restrictEquivalence`, `ColoredBraid.restrictEquivalenceDiscrete`.
* `ColoredBraid.evalEquivalence`, with `evalEquivalence_functor_obj`,
  `evalEquivalence_functor_map` and `evalEquivalence_inverse_obj`.

## Size, choice and computability

`A : Type u`, and `C : Type u₁` with morphisms in `Type v₁`. The families `A → C` form mathlib's
product category `CategoryTheory.pi`, with morphisms in `Type (max u v₁)`, and
`restrictEquivalenceDiscrete` replaces them by the functors `Discrete A ⥤ C`. The colors of the
one-color case are `PUnit.{u + 1}`. No definition is marked `noncomputable`.
-/

@[expose] public section

namespace ProjectEpisteme

open CategoryTheory MonoidalCategory BraidedCategory

universe v₁ u₁ u

namespace ColoredBraid

open BraidInterpretation

variable (A : Type u) (C : Type u₁) [Category.{v₁} C] [MonoidalCategory C] [BraidedCategory C]

/-! ## Interpretation and restriction as functors -/

/-- The interpretation, as a functor from the families of objects of `C` indexed by the colors
to the braided functors out of the colored braid category. -/
def interpFunctor : (A → C) ⥤ BraidedFunctor (ColoredBraid A) C where
  obj F := BraidedFunctor.of (interp F)
  map f := BraidedFunctor.homMk (interpNatTrans f)
  map_id _ := BraidedFunctor.hom_ext interpNatTrans_id
  map_comp f g := BraidedFunctor.hom_ext (interpNatTrans_comp f g)

/-- The restriction of a braided functor out of the colored braid category to the one-letter
words: its values on the generating objects. -/
def restrictOf : BraidedFunctor (ColoredBraid A) C ⥤ (A → C) where
  obj G := G.toFunctor.obj ∘ of
  map α := fun a ↦ α.hom.app (of a)
  map_id _ := rfl
  map_comp _ _ := rfl

variable {A C}

@[simp]
theorem interpFunctor_obj_toFunctor (F : A → C) :
    ((interpFunctor A C).obj F).toFunctor = interp F :=
  rfl

@[simp]
theorem interpFunctor_map_hom {F F' : A → C} (f : F ⟶ F') :
    ((interpFunctor A C).map f).hom = interpNatTrans f :=
  rfl

@[simp]
theorem restrictOf_obj (G : BraidedFunctor (ColoredBraid A) C) (a : A) :
    (restrictOf A C).obj G a = G.obj (of a) :=
  rfl

@[simp]
theorem restrictOf_map {G G' : BraidedFunctor (ColoredBraid A) C} (α : G ⟶ G') (a : A) :
    (restrictOf A C).map α a = α.hom.app (of a) :=
  rfl

/-! ## The two composites -/

/-- The value of the interpretation at a one-letter word is the letter, up to the right
unitor. -/
def interpObjOfIso (F : A → C) (a : A) : (interp F).obj (of a) ≅ F a :=
  ρ_ (F a)

/-- The value at a one-letter word of the natural transformation that a family of morphisms
defines is the morphism at that letter. -/
@[reassoc]
theorem interpNatTrans_app_of {F F' : A → C} (f : ∀ a, F a ⟶ F' a) (a : A) :
    (interpNatTrans f).app (of a) ≫ (interpObjOfIso F' a).hom =
      (interpObjOfIso F a).hom ≫ f a := by
  change (f a ⊗ₘ 𝟙 (𝟙_ C)) ≫ (ρ_ (F' a)).hom = (ρ_ (F a)).hom ≫ f a
  rw [tensorHom_id, rightUnitor_naturality]

/-- A braided functor out of the colored braid category is isomorphic, as a braided functor, to
the interpretation of its values on the one-letter words. -/
def isoInterpOf (G : BraidedFunctor (ColoredBraid A) C) :
    G ≅ BraidedFunctor.of (interp (G.toFunctor.obj ∘ of)) :=
  BraidedFunctor.isoMk (isoInterp G.toFunctor)

variable (A C)

/-- Interpreting a family of objects and restricting to the one-letter words gives the family
back. -/
def interpRestrictIso : interpFunctor A C ⋙ restrictOf A C ≅ 𝟭 (A → C) :=
  NatIso.ofComponents (fun F ↦ Pi.isoMk fun a ↦ interpObjOfIso F a)
    (fun {_ _} f ↦ funext fun a ↦ interpNatTrans_app_of f a)

/-- Restricting a braided functor to the one-letter words and interpreting the result gives the
functor back. -/
def restrictInterpIso :
    𝟭 (BraidedFunctor (ColoredBraid A) C) ≅ restrictOf A C ⋙ interpFunctor A C :=
  NatIso.ofComponents (fun G ↦ isoInterpOf G)
    (fun {_ _} α ↦ BraidedFunctor.hom_ext (isoInterp_hom_naturality α.hom))

/-! ## The universal property -/

/-- The universal property of the colored braid category: restriction to the one-letter words
is an equivalence between the braided functors from `ColoredBraid A` to a braided monoidal
category `C`, with monoidal natural transformations, and the families of objects of `C` indexed
by the colors. Its inverse is the interpretation. -/
def restrictEquivalence : BraidedFunctor (ColoredBraid A) C ≌ (A → C) :=
  CategoryTheory.Equivalence.mk (restrictOf A C) (interpFunctor A C) (restrictInterpIso A C)
    (interpRestrictIso A C)

@[simp]
theorem restrictEquivalence_functor : (restrictEquivalence A C).functor = restrictOf A C :=
  rfl

@[simp]
theorem restrictEquivalence_inverse : (restrictEquivalence A C).inverse = interpFunctor A C :=
  rfl

instance : (restrictOf A C).IsEquivalence :=
  (restrictEquivalence A C).isEquivalence_functor

instance : (interpFunctor A C).IsEquivalence :=
  (restrictEquivalence A C).isEquivalence_inverse

/-- The universal property with the families of objects written as functors from the discrete
category of the colors. -/
def restrictEquivalenceDiscrete : BraidedFunctor (ColoredBraid A) C ≌ (Discrete A ⥤ C) :=
  (restrictEquivalence A C).trans (piEquivalenceFunctorDiscrete A C)

/-- `JS86-S4-04` The case of one color: evaluation at the one-letter word is an equivalence
between the braided functors from the colored braid category on one color to a braided monoidal
category `C`, with monoidal natural transformations, and `C`. -/
def evalEquivalence : BraidedFunctor (ColoredBraid PUnit.{u + 1}) C ≌ C :=
  (restrictEquivalenceDiscrete PUnit.{u + 1} C).trans Functor.equiv

theorem evalEquivalence_functor_obj (G : BraidedFunctor (ColoredBraid PUnit.{u + 1}) C) :
    (evalEquivalence C).functor.obj G = G.obj (of PUnit.unit) :=
  rfl

theorem evalEquivalence_functor_map {G G' : BraidedFunctor (ColoredBraid PUnit.{u + 1}) C}
    (α : G ⟶ G') : (evalEquivalence C).functor.map α = α.hom.app (of PUnit.unit) :=
  rfl

/-- The inverse of evaluation sends an object to the interpretation of the constant family. -/
theorem evalEquivalence_inverse_obj (X : C) :
    ((evalEquivalence C).inverse.obj X).toFunctor = interp (A := PUnit.{u + 1}) (fun _ ↦ X) :=
  rfl

end ColoredBraid

/-! ## Axiom audit -/

/-- info: 'ProjectEpisteme.ColoredBraid.restrictEquivalence' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms ColoredBraid.restrictEquivalence

/-- info: 'ProjectEpisteme.ColoredBraid.evalEquivalence' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms ColoredBraid.evalEquivalence

end ProjectEpisteme
