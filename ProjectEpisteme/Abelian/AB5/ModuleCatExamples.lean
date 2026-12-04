/-
Copyright (c) 2026 Masahiko G. Yamada. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Algebra.Category.ModuleCat.AB
public import ProjectEpisteme.Abelian.AB5.Grothendieck

/-!
# The axioms AB 3)–AB 5) and a generator in categories of modules

Examples for the Abelian track.

Source: A. Grothendieck, "Sur quelques points d'algèbre homologique", Tôhoku Math. J. 9 (1957),
§1.9, Example 1.9.2, read in M. Barr's English translation, p. 14: in the category of unital
left modules over a unital ring `U`, the module `U` is a generator. The other statements of
this file are not items of the source. They check that the hypotheses of Theorem 1.10.1, as
`ProjectEpisteme/Abelian/AB5/` states them, hold in the category of modules over a ring, and
that the definition of a generator has the direction of the source.

## Main declarations

* `ModuleCatExamples.ab3_moduleCat`, `ab4_moduleCat`, `ab5_moduleCat`: the category of modules
  satisfies AB 3), AB 4) and AB 5) as the paper states them.
* `ModuleCatExamples.isGenerator_moduleCat_of_self`: Example 1.9.2, `R` is a generator of the
  category of `R`-modules.
* `ModuleCatExamples.enoughInjectives_moduleCat`: Theorem 1.10.1 applies to modules.
* `ModuleCatExamples.not_isGenerator_zero`: the zero module is not a generator of the category
  of abelian groups, so the definition is not satisfied by every object.

## Direction

In `isGenerator_moduleCat_of_self` the morphism `R ⟶ M` that does not factor through a proper
submodule of `M` is `r ↦ r • x` for an element `x` outside the submodule: morphisms go from the
generator to the object.

## Size, choice and computability

`R : Type u` and its modules are in the same universe `u`, so that `ModuleCat.{u} R` has its
objects in `Type (u + 1)` and its morphisms in `Type u`, and the axioms are stated for families
indexed in `Type u`. The statements are propositions and depend on `Classical.choice`.
-/

@[expose] public section

namespace ProjectEpisteme.ModuleCatExamples

open CategoryTheory Limits

universe u

variable (R : Type u) [Ring R]

/-- The category of modules over a ring satisfies AB 3) of Tôhoku §1.5, p. 8. -/
theorem ab3_moduleCat : Tohoku.AB3.{u} (ModuleCat.{u} R) :=
  inferInstance

/-- The category of modules over a ring satisfies AB 5) of Tôhoku §1.5, p. 9, in the lattice
form of the paper. mathlib proves that its filtered colimits are exact. -/
theorem ab5_moduleCat : Tohoku.AB5.{u} (ModuleCat.{u} R) :=
  Tohoku.ab5_of_ab5OfSize

/-- The category of modules over a ring satisfies AB 4) of Tôhoku §1.5, p. 8. -/
theorem ab4_moduleCat : Tohoku.AB4.{u} (ModuleCat.{u} R) :=
  (ab5_moduleCat R).ab4

/-- `TOHOKU-C1S9-02` (Tôhoku §1.9, Examples 1.9.2, p. 14).
Example 1.9.2 of Tôhoku §1.9, p. 14: a ring `R`, considered as a left module over itself, is
a generator of the category of left `R`-modules. -/
theorem isGenerator_moduleCat_of_self : Tohoku.IsGenerator (ModuleCat.of R R) := by
  refine (Tohoku.isGenerator_iff_isSeparator _).2 ((isSeparator_def _).2 fun X Y f g h => ?_)
  ext x
  simpa using congr($(h (ModuleCat.ofHom (LinearMap.toSpanSingleton R X x))) (1 : R))

/-- Theorem 1.10.1 of Tôhoku §1.10, p. 16, applies to the category of modules over a ring, which
therefore has enough injectives. -/
theorem enoughInjectives_moduleCat : EnoughInjectives (ModuleCat.{u} R) :=
  Tohoku.enoughInjectives_of_ab5_of_isGenerator (ab5_moduleCat R)
    (isGenerator_moduleCat_of_self R)

/-- The zero module is not a generator of the category of abelian groups, in the sense of
Tôhoku §1.9, p. 14: every morphism from it to `ℤ` factors through the zero subobject of `ℤ`,
which is not `ℤ`. -/
theorem not_isGenerator_zero : ¬Tohoku.IsGenerator (ModuleCat.of ℤ PUnit.{1}) := by
  intro h
  have hA : ¬IsZero (ModuleCat.of ℤ ℤ) := fun hz =>
    have := ModuleCat.subsingleton_of_isZero hz
    zero_ne_one (Subsingleton.elim (0 : ℤ) 1)
  have := Subobject.nontrivial_of_not_isZero hA
  obtain ⟨u, hu⟩ := h (ModuleCat.of ℤ ℤ) ⊥ bot_ne_top
  have hu₀ : u = 0 := (ModuleCat.isZero_of_subsingleton (ModuleCat.of ℤ PUnit.{1})).eq_of_src u 0
  exact hu (hu₀ ▸ Subobject.factors_zero)

end ProjectEpisteme.ModuleCatExamples
