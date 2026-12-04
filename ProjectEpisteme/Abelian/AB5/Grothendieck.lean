/-
Copyright (c) 2026 Masahiko G. Yamada. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.Basic
public import Mathlib.CategoryTheory.Preadditive.Injective.Basic
public import ProjectEpisteme.Abelian.AB5.Comparison
public import ProjectEpisteme.Abelian.AB5.Generator

import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.EnoughInjectives
import Mathlib.CategoryTheory.Preadditive.Injective.LiftingProperties

/-!
# AB 5) and a generator give enough injectives: Theorem 1.10.1 of the Tôhoku paper

Library layer of the Abelian track.

Source: A. Grothendieck, "Sur quelques points d'algèbre homologique", Tôhoku Math. J. 9 (1957),
§1.10, Theorem 1.10.1, read in M. Barr's English translation, p. 16. Ledger:
`docs/ledger/tohoku/TOHOKU.md`.

The theorem says: if an abelian category `C` satisfies AB 5) (§1.5) and admits a generator
(§1.9), then every object of `C` has a monomorphism into an injective object. mathlib proves
that a Grothendieck abelian category has enough injectives
(`CategoryTheory.IsGrothendieckAbelian.enoughInjectives`), where
`CategoryTheory.IsGrothendieckAbelian.{w} C` says that `C` is locally `w`-small, has exact
filtered colimits of size `w` and has a separator. This file shows that the hypotheses of the
paper give mathlib's class, and concludes.

## Main declarations

* `Tohoku.isGrothendieckAbelian_of_ab5_of_isGenerator`: a locally `w`-small abelian category with
  AB 5) of the paper and a generator in the sense of the paper is Grothendieck abelian in the
  sense of mathlib.
* `Tohoku.enoughInjectives_of_ab5_of_isGenerator`: Theorem 1.10.1, as mathlib's
  `EnoughInjectives C`.
* `Tohoku.exists_mono_injective_of_ab5_of_isGenerator`: Theorem 1.10.1 in the words of the
  paper.
* `Tohoku.exists_functor_mono_injective_of_ab5_of_isGenerator`: the functor `M` of the paper,
  with a natural monomorphism `A ⟶ M(A)` into an injective object.

## The proof

The hypotheses are translated by `Tohoku.AB5.ab5OfSize`
(`ProjectEpisteme/Abelian/AB5/Comparison.lean`) and `Tohoku.isGenerator_iff_isSeparator`
(`ProjectEpisteme/Abelian/AB5/Generator.lean`). The proof that a Grothendieck abelian category
has enough injectives is mathlib's, by the small object argument applied to the monomorphisms
into the separator. The paper sketches a transfinite construction of the same kind, in which
Lemma 1 reduces injectivity to the extension of the morphisms from the subobjects of the
generator. mathlib's counterpart of Lemma 1 is
`CategoryTheory.IsGrothendieckAbelian.generatingMonomorphisms_rlp`; the lemma is not restated
here. The functor `M` of the paper is obtained from mathlib's functorial factorization of a
morphism as a monomorphism followed by a morphism with the right lifting property with respect
to the monomorphisms, applied to the morphisms `A ⟶ 0`.

## Size, choice and computability

`C : Type u` has its morphisms in `Type v`, and `w` is the universe of the index types of
AB 5). The paper assumes that the morphisms between two objects form a set; here `C` is locally
`w`-small (`LocallySmall.{w} C`). For the modules over a ring `R : Type u` the three universes
are `u + 1`, `u` and `u`. The declarations are propositions, and they depend on
`Classical.choice`: mathlib's proof uses well-orderings and chosen colimits.
-/

@[expose] public section

namespace ProjectEpisteme.Tohoku

open CategoryTheory Limits

universe w v u

variable {C : Type u} [Category.{v} C] [Abelian C]

/-- An abelian category which is locally `w`-small, satisfies AB 5) of Tôhoku §1.5 for the
families indexed in `Type w`, and has a generator in the sense of Tôhoku §1.9 is a Grothendieck
abelian category in the sense of mathlib. These are the hypotheses of Theorem 1.10.1 of
Tôhoku §1.10, p. 16; the paper assumes that the morphisms between two objects form a set. -/
theorem isGrothendieckAbelian_of_ab5_of_isGenerator [LocallySmall.{w} C] (h : AB5.{w} C) {U : C}
    (hU : IsGenerator U) : IsGrothendieckAbelian.{w} C where
  hasFilteredColimitsOfSize := h.hasFilteredColimitsOfSize
  ab5OfSize := h.ab5OfSize
  hasSeparator := ⟨U, (isGenerator_iff_isSeparator U).1 hU⟩

/-- `TOHOKU-C1S10-01` (Tôhoku §1.10, Theorem 1.10.1, p. 16).
If `C` satisfies AB 5) and admits a generator, then `C` has enough injectives. The proof is mathlib's
`CategoryTheory.IsGrothendieckAbelian.enoughInjectives`. -/
theorem enoughInjectives_of_ab5_of_isGenerator [LocallySmall.{w} C] (h : AB5.{w} C) {U : C}
    (hU : IsGenerator U) : EnoughInjectives C :=
  have := isGrothendieckAbelian_of_ab5_of_isGenerator h hU
  IsGrothendieckAbelian.enoughInjectives.{w}

/-- Theorem 1.10.1 of Tôhoku §1.10, p. 16, in the words of the paper: if `C` satisfies AB 5) and
admits a generator, then every object `A` of `C` has a monomorphism into an injective object. -/
theorem exists_mono_injective_of_ab5_of_isGenerator [LocallySmall.{w} C] (h : AB5.{w} C) {U : C}
    (hU : IsGenerator U) (A : C) : ∃ (M : C) (f : A ⟶ M), Injective M ∧ Mono f := by
  have := enoughInjectives_of_ab5_of_isGenerator h hU
  obtain ⟨p⟩ := EnoughInjectives.presentation A
  exact ⟨p.J, p.f, p.injective, p.mono⟩

section Functorial

open ZeroObject MorphismProperty

/-- `TOHOKU-C1S10-R02` (Tôhoku §1.10, p. 16, after the statement of Theorem 1.10.1).
If `C` satisfies AB 5) and admits a generator, there are a functor `M : C ⥤ C` and a natural
transformation `f` from the identity functor to `M` such that, for every object `A`, the object
`M.obj A` is injective and `f.app A : A ⟶ M.obj A` is a monomorphism. Here `M` sends `A` to the
middle object of mathlib's functorial factorization of `A ⟶ 0` as a monomorphism followed by a
morphism with the right lifting property with respect to the monomorphisms, which the small
object argument gives. The paper constructs `M` by a transfinite iteration. -/
theorem exists_functor_mono_injective_of_ab5_of_isGenerator [LocallySmall.{w} C]
    (h : AB5.{w} C) {U : C} (hU : IsGenerator U) :
    ∃ (M : C ⥤ C) (f : 𝟭 C ⟶ M), ∀ A : C, Injective (M.obj A) ∧ Mono (f.app A) := by
  have := isGrothendieckAbelian_of_ab5_of_isGenerator h hU
  let data := functorialFactorizationData (monomorphisms C) (monomorphisms C).rlp
  let Z : C ⥤ Arrow C :=
    { obj := fun X => Arrow.mk (0 : X ⟶ (0 : C))
      map := fun f => Arrow.homMk f (𝟙 _) }
  refine ⟨Z ⋙ data.Z, Functor.whiskerLeft Z data.i, fun A => ⟨?_, data.hi _⟩⟩
  have hp := data.hp (Arrow.mk (0 : A ⟶ (0 : C)))
  rw [(isZero_zero C).eq_of_tgt (data.p.app (Arrow.mk (0 : A ⟶ (0 : C)))) 0] at hp
  exact (injective_iff_rlp_monomorphisms_zero _).2 hp

end Functorial

end ProjectEpisteme.Tohoku
