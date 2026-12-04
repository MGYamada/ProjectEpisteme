/-
Copyright (c) 2026 Masahiko G. Yamada. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.CategoryTheory.Preadditive.Injective.Basic

/-!
# Effaceable functors

Library layer of the Abelian track: the effaceable functors of Grothendieck's Tôhoku paper.

Source: A. Grothendieck, "Sur quelques points d'algèbre homologique", Tôhoku Math. J. 9 (1957),
in the English translation of M. Barr, "Some aspects of homological algebra", §2.2, p. 22.
Ledger: `docs/ledger/tohoku/TOHOKU.md`.

The source calls an additive functor `F : C ⟶ C′` from an abelian category to an additive
category effaceable when every object `A` of `C` has a monomorphism `u : A ⟶ M` with
`F(u) = 0`, and remarks that, when every object of `C` has a monomorphism into an injective
object, this is equivalent to `F(M) = 0` for every injective object `M`. The predicate
`Effaceable` is stated for a functor from any category to a category with zero morphisms; the
remark needs no more.

## Main declarations

* `Effaceable G`: every object `A` has a monomorphism `u : A ⟶ M` with `G.map u = 0`.
* `Effaceable.isZero_obj_of_injective`: an effaceable functor sends injective objects to zero
  objects.
* `Effaceable.of_isZero_obj_of_injective`: if the source has enough injectives, a functor that
  sends injective objects to zero objects is effaceable.
* `effaceable_iff_isZero_obj_of_injective`: the equivalence of the remark.

## Choice and computability

`Effaceable` is a proposition and this file has no `noncomputable` definition. The proofs use
mathlib's `Injective.factorThru`, `Injective.under` and `Injective.ι`, which choose a
factorization through a monomorphism and an injective presentation with `Classical.choice`.
-/

@[expose] public section

namespace ProjectEpisteme

open CategoryTheory Limits

universe v₁ v₂ u₁ u₂

variable {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D] [HasZeroMorphisms D]

/-- `TOHOKU-C2S2-D02` (Tôhoku §2.2, p. 22).
A functor `G` is effaceable if every object `A` has a monomorphism `u : A ⟶ M` with
`G.map u = 0`. The source states it for an additive functor from an abelian category to an
additive category. -/
def Effaceable (G : C ⥤ D) : Prop :=
  ∀ A : C, ∃ (M : C) (u : A ⟶ M), Mono u ∧ G.map u = 0

namespace Effaceable

variable {G : C ⥤ D}

/-- An effaceable functor sends every injective object to a zero object: a monomorphism
`u : I ⟶ M` from an injective object has a retraction, so `G.map u = 0` gives
`𝟙 (G.obj I) = 0`. Tôhoku §2.2, p. 22. -/
theorem isZero_obj_of_injective (hG : Effaceable G) (I : C) [Injective I] : IsZero (G.obj I) := by
  obtain ⟨M, u, _, hu⟩ := hG I
  rw [IsZero.iff_id_eq_zero, ← G.map_id, ← Injective.comp_factorThru (𝟙 I) u, G.map_comp, hu,
    zero_comp]

/-- If every object has a monomorphism into an injective object, a functor that sends every
injective object to a zero object is effaceable. Tôhoku §2.2, p. 22. -/
theorem of_isZero_obj_of_injective [EnoughInjectives C]
    (h : ∀ I : C, Injective I → IsZero (G.obj I)) : Effaceable G :=
  fun A => ⟨Injective.under A, Injective.ι A, inferInstance,
    (h (Injective.under A) inferInstance).eq_of_tgt _ _⟩

end Effaceable

/-- `TOHOKU-C2S2-R03` (Tôhoku §2.2, p. 22).
If every object has a monomorphism into an injective object, a functor is effaceable if and
only if it sends every injective object to a zero object. -/
theorem effaceable_iff_isZero_obj_of_injective [EnoughInjectives C] (G : C ⥤ D) :
    Effaceable G ↔ ∀ I : C, Injective I → IsZero (G.obj I) :=
  ⟨fun hG I _ => hG.isZero_obj_of_injective I, Effaceable.of_isZero_obj_of_injective⟩

/-! ## Axiom audit -/

/-- info: 'ProjectEpisteme.effaceable_iff_isZero_obj_of_injective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms effaceable_iff_isZero_obj_of_injective

end ProjectEpisteme
