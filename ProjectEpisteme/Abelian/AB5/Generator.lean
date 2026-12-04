/-
Copyright (c) 2026 Masahiko G. Yamada. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.CategoryTheory.Abelian.Basic
public import Mathlib.CategoryTheory.Generator.Basic
public import Mathlib.CategoryTheory.Subobject.Limits

/-!
# Generators as the Tôhoku paper states them

Library layer of the Abelian track.

Source: A. Grothendieck, "Sur quelques points d'algèbre homologique", Tôhoku Math. J. 9 (1957),
§1.9, read in M. Barr's English translation, p. 14.

The paper calls a family `(Uᵢ)` of objects of a category `C` a family of generators if for
every object `A` and every subobject `B ≠ A` there are an index `i` and a morphism `u : Uᵢ ⟶ A`
which does not come from a morphism `Uᵢ ⟶ B`, and calls `U` a generator if the family `{U}` is
a family of generators. mathlib calls an object `G` a separator when the morphisms from `G`
distinguish morphisms: `f = g` as soon as `h ≫ f = h ≫ g` for every `h : G ⟶ X`
(`CategoryTheory.IsSeparator`), and calls a property of objects separating when the morphisms
from the objects with the property do (`CategoryTheory.ObjectProperty.IsSeparating`). The two
notions agree in a category with equalizers in which a morphism that is both a monomorphism and
an epimorphism is an isomorphism, so in every abelian category.

## Main declarations

* `Tohoku.IsGeneratingFamily`, `Tohoku.IsGenerator`: the definitions of §1.9. A subobject `B`
  of `A` is `B : Subobject A`, `B ≠ A` is `B ≠ ⊤`, and `u` comes from a morphism into `B` when
  `B.Factors u`.
* `Tohoku.isGeneratingFamily_iff_isSeparating`, `Tohoku.isGenerator_iff_isSeparator`: the
  comparison with mathlib.
* `Tohoku.isGeneratingFamily_iff_isGenerator_sigma`: Proposition 1.9.1, (a) ⇔ (b).
* `Tohoku.isGenerator_iff_exists_epi_sigma`: Proposition 1.9.1, (b) ⇔ (c).

## Direction

A generator maps to the objects: the morphisms of the definition are `u : U ⟶ A`, and in
Proposition 1.9.1 (c) the direct sum of copies of `U` maps onto `A` by an epimorphism
`p : ∐ (fun _ : I => U) ⟶ A`.

## Size, choice and computability

`C : Type u` has its morphisms in `Type v`. The definitions need no assumption on `C` and are
propositions. The index type of a family is `ι : Type w` for any universe `w`. In
`isGenerator_iff_exists_epi_sigma` the index types of the direct sums are in the universe `w`
of AB 3), and `C` is locally `w`-small so that the set of morphisms `U ⟶ A` of the paper's
proof is in bijection with a type of `Type w`; this uses `Classical.choice`
(`equivShrink`), as do the chosen coproducts and equalizers.
-/

@[expose] public section

namespace ProjectEpisteme.Tohoku

open CategoryTheory Limits

universe w v u

variable {C : Type u} [Category.{v} C]

/-- `TOHOKU-C1S9-D01` (Tôhoku §1.9, p. 14).
A family `(Uᵢ)` of objects of `C` is a family of generators of `C` if for every object `A`
and every subobject `B ≠ A` of `A` there are an index `i` and a morphism `u : Uᵢ ⟶ A` which does
not come from a morphism `Uᵢ ⟶ B`, that is, which does not factor through `B` (Tôhoku §1.9,
p. 14). -/
def IsGeneratingFamily {ι : Type w} (U : ι → C) : Prop :=
  ∀ (A : C) (B : Subobject A), B ≠ ⊤ → ∃ (i : ι) (u : U i ⟶ A), ¬B.Factors u

/-- `TOHOKU-C1S9-D02` (Tôhoku §1.9, p. 14).
An object `U` of `C` is a generator of `C` if for every object `A` and every subobject
`B ≠ A` of `A` there is a morphism `u : U ⟶ A` which does not factor through `B` (Tôhoku §1.9,
p. 14). The paper says: the family `{U}` is a family of generators; see
`isGenerator_iff_isGeneratingFamily`. -/
def IsGenerator (U : C) : Prop :=
  ∀ (A : C) (B : Subobject A), B ≠ ⊤ → ∃ u : U ⟶ A, ¬B.Factors u

/-- An object `U` is a generator if and only if the family `{U}` is a family of generators
(Tôhoku §1.9, p. 14). -/
theorem isGenerator_iff_isGeneratingFamily (U : C) :
    IsGenerator U ↔ IsGeneratingFamily fun _ : PUnit.{w + 1} => U :=
  ⟨fun h A B hB => let ⟨u, hu⟩ := h A B hB; ⟨⟨⟩, u, hu⟩,
    fun h A B hB => let ⟨_, u, hu⟩ := h A B hB; ⟨u, hu⟩⟩

/-- A family of objects is a family of generators in the sense of Tôhoku §1.9, p. 14, if and
only if it is separating in the sense of mathlib: two morphisms `f g : X ⟶ Y` are equal as soon
as `h ≫ f = h ≫ g` for every morphism `h` from an object of the family to `X`. The category has
equalizers and is balanced; every abelian category is. -/
theorem isGeneratingFamily_iff_isSeparating [HasEqualizers C] [Balanced C] {ι : Type w}
    (U : ι → C) : IsGeneratingFamily U ↔ ObjectProperty.IsSeparating (ObjectProperty.ofObj U) := by
  constructor
  · intro hU X Y f g hfg
    by_contra hne
    obtain ⟨i, u, hu⟩ := hU X (equalizerSubobject f g) fun htop =>
      have : IsIso (equalizer.ι f g) := (Subobject.isIso_iff_mk_eq_top _).2 htop
      hne eq_of_epi_equalizer
    exact hu (equalizerSubobject_factors f g u (hfg _ ⟨i⟩ u))
  · intro hU A B hB
    by_contra hcon
    refine hB (Subobject.eq_of_le_of_isDetecting hU.isDetecting B ⊤ le_top ?_)
    rintro _ ⟨i⟩ f -
    by_contra hf
    exact hcon ⟨i, f, hf⟩

/-- An object is a generator in the sense of Tôhoku §1.9, p. 14, if and only if it is a
separator in the sense of mathlib: two morphisms `f g : X ⟶ Y` are equal as soon as
`h ≫ f = h ≫ g` for every `h : U ⟶ X`. The category has equalizers and is balanced; every
abelian category is. -/
theorem isGenerator_iff_isSeparator [HasEqualizers C] [Balanced C] (U : C) :
    IsGenerator U ↔ IsSeparator U :=
  (isGenerator_iff_isGeneratingFamily.{0} U).trans (isGeneratingFamily_iff_isSeparating _)

/-- If `(Uᵢ)` is a family of generators, a subobject `B` of `A` is determined by the set of
morphisms `Uᵢ ⟶ A` that factor through `B` (Tôhoku §1.9, p. 14). The category has pullbacks and
equalizers and is balanced; every abelian category is. -/
theorem IsGeneratingFamily.subobject_ext [HasPullbacks C] [HasEqualizers C] [Balanced C]
    {ι : Type w} {U : ι → C} (hU : IsGeneratingFamily U) {A : C} (B B' : Subobject A)
    (h : ∀ (i : ι) (u : U i ⟶ A), B.Factors u ↔ B'.Factors u) : B = B' := by
  refine Subobject.eq_of_isDetecting ((isGeneratingFamily_iff_isSeparating U).1 hU).isDetecting
    B B' ?_
  rintro _ ⟨i⟩ f
  exact h i f

/-- `TOHOKU-C1S9-R01` (Tôhoku §1.9, p. 14).
If a locally `w`-small category has a family of generators indexed by a type of `Type w`,
the subobjects of each object form a set: they are in bijection with a type of `Type w`
(Tôhoku §1.9, p. 14). The category has pullbacks and equalizers and is balanced; every abelian
category is. -/
theorem IsGeneratingFamily.wellPowered [HasPullbacks C] [HasEqualizers C] [Balanced C]
    [LocallySmall.{w} C] {ι : Type w} {U : ι → C} (hU : IsGeneratingFamily U) :
    WellPowered.{w} C :=
  wellPowered_of_isDetecting ((isGeneratingFamily_iff_isSeparating U).1 hU).isDetecting

/-- `TOHOKU-C1S9-01` (Tôhoku §1.9, Proposition 1.9.1, p. 14).
Proposition 1.9.1 of Tôhoku §1.9, p. 14, (a) ⇔ (b): a family `(Uᵢ)` of objects of an abelian
category which has a direct sum `U` is a family of generators if and only if `U` is a
generator. -/
theorem isGeneratingFamily_iff_isGenerator_sigma [Abelian C] {ι : Type w} (U : ι → C)
    [HasCoproduct U] : IsGeneratingFamily U ↔ IsGenerator (∐ U) := by
  rw [isGeneratingFamily_iff_isSeparating, isGenerator_iff_isSeparator, isSeparator_sigma]

/-- Proposition 1.9.1 of Tôhoku §1.9, p. 14, (b) ⇔ (c): in an abelian category with AB 3), an
object `U` is a generator if and only if every object `A` is a quotient of a direct sum of
objects all identical to `U`. The index type of the direct sum is in the universe `w` of AB 3);
for (b) ⇒ (c) the paper takes the set of morphisms `U ⟶ A`, which is in bijection with a type
of the universe `w` because `C` is locally `w`-small. -/
theorem isGenerator_iff_exists_epi_sigma [Abelian C] [LocallySmall.{w} C] [HasCoproducts.{w} C]
    (U : C) :
    IsGenerator U ↔ ∀ A : C, ∃ (I : Type w) (p : (∐ fun _ : I => U) ⟶ A), Epi p := by
  rw [isGenerator_iff_isSeparator]
  constructor
  · intro hU A
    refine ⟨Shrink.{w} (U ⟶ A), Sigma.desc fun i => (equivShrink (U ⟶ A)).symm i,
      ⟨fun a b hab => hU.def a b fun h => ?_⟩⟩
    simpa using Sigma.ι (fun _ : Shrink.{w} (U ⟶ A) => U) (equivShrink (U ⟶ A) h) ≫= hab
  · intro hU
    rw [isSeparator_def]
    intro X Y f g hfg
    obtain ⟨I, p, _⟩ := hU X
    rw [← cancel_epi p]
    ext i
    simpa using hfg (Sigma.ι (fun _ : I => U) i ≫ p)

end ProjectEpisteme.Tohoku
