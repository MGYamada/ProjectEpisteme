/-
Copyright (c) 2026 Masahiko G. Yamada. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.CategoryTheory.Abelian.RightDerived

/-!
# The right derived functors of an additive functor are additive

Library layer of the Abelian track.

Source: A. Grothendieck, "Sur quelques points d'algèbre homologique", Tôhoku Math. J. 9 (1957),
in the English translation of M. Barr, "Some aspects of homological algebra", §2.1, p. 20 (a
∂-functor is a system of additive functors) and §2.3, p. 24 (the right derived functors `RⁱF`).

mathlib defines `CategoryTheory.Functor.rightDerived` for an additive functor `F : C ⥤ D` out of
an abelian category with injective resolutions, as the composite of the functor to the homotopy
category `HomotopyCategory D (ComplexShape.up ℕ)` that applies `F` to an injective resolution,
and of the homology functor. The pinned mathlib has no instance saying that `F.rightDerived n`
is additive. This file adds it: the sum of two morphisms of complexes that lift `f` and `g` to
injective resolutions lifts `f + g`, and `F.rightDerived n` is computed on any lift
(`CategoryTheory.Functor.rightDerived_map_eq`).

## Size, choice and computability

The objects and the morphisms of `C` and of `D` are in separate universes. The instance is a
proposition. `F.rightDerived n` depends on `Classical.choice`, through the injective resolutions
chosen by `HasInjectiveResolutions C`.
-/

@[expose] public section

namespace ProjectEpisteme

open CategoryTheory Category

universe v v' u u'

variable {C : Type u} [Category.{v} C] [Abelian C] [HasInjectiveResolutions C]
  {D : Type u'} [Category.{v'} D] [Abelian D]

/-- The right derived functors `RⁿF` of an additive functor `F` are additive, as the functors of
a ∂-functor are (Tôhoku §2.1, p. 20, and §2.3, p. 24). -/
instance rightDerived_additive (F : C ⥤ D) [F.Additive] (n : ℕ) :
    (F.rightDerived n).Additive where
  map_add {X Y f g} := by
    rw [F.rightDerived_map_eq n f (InjectiveResolution.desc f _ _) (by simp),
      F.rightDerived_map_eq n g (InjectiveResolution.desc g _ _) (by simp),
      F.rightDerived_map_eq n (f + g)
        (InjectiveResolution.desc f (injectiveResolution Y) (injectiveResolution X) +
          InjectiveResolution.desc g _ _) (by simp [Functor.map_add]),
      Functor.map_add, Preadditive.add_comp, Preadditive.comp_add]

end ProjectEpisteme
