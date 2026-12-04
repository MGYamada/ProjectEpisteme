/-
Copyright (c) 2026 Masahiko G. Yamada. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import ProjectEpisteme.Abelian.AB5.Grothendieck

import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.EnoughInjectives
import Mathlib.CategoryTheory.Preadditive.Injective.LiftingProperties

/-!
# Injectivity tested on the subobjects of a generator: Lemma 1 of §1.10 of the Tôhoku paper

Library layer of the Abelian track, phase 3B of the design
(`docs/Project_Episteme_Design.md`, §3).

Source: A. Grothendieck, "Sur quelques points d'algèbre homologique", Tôhoku Math. J. 9 (1957),
§1.10, Lemma 1 in the proof of Theorem 1.10.1, read in M. Barr's English translation, p. 16.
Ledger: `docs/ledger/tohoku/TOHOKU.md`.

The lemma says: if an abelian category `C` satisfies AB 5) and `U` is a generator, an object
`M` is injective if and only if, for every subobject `V` of `U`, every morphism `V ⟶ M` extends
to a morphism `U ⟶ M`. For the modules over a ring, with `U` the ring, this is Baer's criterion.

mathlib's counterpart is `CategoryTheory.IsGrothendieckAbelian.generatingMonomorphisms_rlp`: in a
Grothendieck abelian category with a separator `G`, a morphism `p : X ⟶ Y` has the right lifting
property with respect to the inclusions `V.arrow : V ⟶ G` of the subobjects of `G` if and only if
it has it with respect to all monomorphisms. This file specializes it to `p : M ⟶ 0`, for which
the lifting property with respect to a monomorphism `i` says that every morphism from the source
of `i` to `M` extends along `i`, and translates the hypotheses of the paper.

## Main declarations

* `Tohoku.injective_iff_forall_subobject_extends_of_isSeparator`: the lemma for a Grothendieck
  abelian category and a separator, in the sense of mathlib.
* `Tohoku.injective_iff_forall_subobject_extends`: Lemma 1, with AB 5) and the generator of the
  paper.

## The proof

Only "if" needs the hypotheses. The paper takes a morphism `u : B ⟶ M` from a subobject `B` of
`A` and, by Zorn's lemma, a maximal extension of `u` to a subobject of `A`; the set of the
extensions is inductive by the second formulation of AB 5) (§1.5, ledger row `TOHOKU-C1S5-R04`).
If the maximal extension were defined on `B ≠ A`, a morphism `j : U ⟶ A` with `j(U) ⊄ B` and
the hypothesis for the subobject `j⁻¹(B)` of `U` would extend it to `j(U) + B`.

mathlib's proof of `generatingMonomorphisms_rlp` replaces the maximal extension by a transfinite
composition of pushouts: every monomorphism `B ⟶ A` is a transfinite composition of pushouts of
the inclusions of the subobjects of the separator (`exists_transfiniteCompositionOfShape` in the
namespace `CategoryTheory.IsGrothendieckAbelian.generatingMonomorphisms`), and the left lifting
property with respect to `M ⟶ 0` passes to pushouts and to transfinite compositions. Each step
of the composition is the paper's passage from `B` to `j(U) + B`, the pushout of `j⁻¹(B) ⟶ U`
along `j⁻¹(B) ⟶ B` (`exists_pushouts` in the same namespace). The hypotheses of the paper give
mathlib's by `Tohoku.isGrothendieckAbelian_of_ab5_of_isGenerator` and
`Tohoku.isGenerator_iff_isSeparator`.

## Direction

The extension of `f : V ⟶ M` to `U` is a morphism `g : U ⟶ M` with `V.arrow ≫ g = f`, where
`V.arrow : V ⟶ U` is the inclusion of the subobject.

## Size, choice and computability

`C : Type u` has its morphisms in `Type v`, and `w` is the universe of the index types of
AB 5). As in `ProjectEpisteme/Abelian/AB5/Grothendieck.lean`, `C` is locally `w`-small
(`LocallySmall.{w} C`); the paper assumes that the morphisms between two objects form a set. The
declarations are propositions, and they depend on `Classical.choice`: mathlib's proof uses
well-orderings and chosen colimits.
-/

@[expose] public section

namespace ProjectEpisteme.Tohoku

open CategoryTheory Limits

universe w v u

variable {C : Type u} [Category.{v} C] [Abelian C]

open ZeroObject in
/-- Lemma 1 of Tôhoku §1.10, p. 16, with the hypotheses of mathlib: in a Grothendieck abelian
category with a separator `G`, an object `M` is injective if and only if, for every subobject
`V` of `G`, every morphism `V ⟶ M` extends to a morphism `G ⟶ M`. This is mathlib's
`CategoryTheory.IsGrothendieckAbelian.generatingMonomorphisms_rlp` for the morphism `M ⟶ 0`. -/
theorem injective_iff_forall_subobject_extends_of_isSeparator [IsGrothendieckAbelian.{w} C]
    {G : C} (hG : IsSeparator G) (M : C) :
    Injective M ↔ ∀ (V : Subobject G) (f : (V : C) ⟶ M), ∃ g : G ⟶ M, V.arrow ≫ g = f := by
  constructor
  · intro _ V f
    exact ⟨Injective.factorThru f V.arrow, Injective.comp_factorThru f V.arrow⟩
  · intro hM
    rw [injective_iff_rlp_monomorphisms_zero,
      ← IsGrothendieckAbelian.generatingMonomorphisms_rlp.{w} hG]
    rintro _ _ _ ⟨V⟩
    refine ⟨fun {f _} _ => ?_⟩
    obtain ⟨l, hl⟩ := hM V f
    exact ⟨⟨{ l := l, fac_left := hl, fac_right := (isZero_zero C).eq_of_tgt _ _ }⟩⟩

/-- `TOHOKU-C1S10-R03` (Tôhoku §1.10, Lemma 1, p. 16).
If an abelian category `C` satisfies AB 5) and `U` is a generator of `C`, an object `M` is
injective if and only if, for every subobject `V` of `U`, every morphism `V ⟶ M` extends to a
morphism `U ⟶ M`. The proof is mathlib's
`CategoryTheory.IsGrothendieckAbelian.generatingMonomorphisms_rlp`, which replaces the maximal
extension of the paper, obtained by Zorn's lemma from the second formulation of AB 5), by a
transfinite composition of pushouts of the inclusions of the subobjects of `U`. As in
`enoughInjectives_of_ab5_of_isGenerator`, `C` is locally `w`-small for the universe `w` of the
index types of AB 5). -/
theorem injective_iff_forall_subobject_extends [LocallySmall.{w} C] (h : AB5.{w} C) {U : C}
    (hU : IsGenerator U) (M : C) :
    Injective M ↔ ∀ (V : Subobject U) (f : (V : C) ⟶ M), ∃ g : U ⟶ M, V.arrow ≫ g = f :=
  have := isGrothendieckAbelian_of_ab5_of_isGenerator h hU
  injective_iff_forall_subobject_extends_of_isSeparator.{w}
    ((isGenerator_iff_isSeparator U).1 hU) M

/-! ## Axiom audit -/

/-- info: 'ProjectEpisteme.Tohoku.injective_iff_forall_subobject_extends_of_isSeparator' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms injective_iff_forall_subobject_extends_of_isSeparator

/-- info: 'ProjectEpisteme.Tohoku.injective_iff_forall_subobject_extends' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms injective_iff_forall_subobject_extends

end ProjectEpisteme.Tohoku
