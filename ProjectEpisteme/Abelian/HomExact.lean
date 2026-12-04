/-
Copyright (c) 2026 Masahiko G. Yamada. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Algebra.Homology.ShortComplex.Ab
public import Mathlib.Algebra.Homology.ShortComplex.Abelian
public import Mathlib.CategoryTheory.Preadditive.Yoneda.Basic

/-!
# Exactness of `0 ⟶ A ⟶ B ⟶ C` tested on the groups of morphisms

Library layer of the Abelian track, phase 3A of the design
(`docs/Project_Episteme_Design.md`, §3).

Source: A. Grothendieck, "Sur quelques points d'algèbre homologique", Tôhoku Math. J. 9 (1957),
§1.4, read in M. Barr's English translation, pp. 7–8. Ledger: `docs/ledger/tohoku/TOHOKU.md`.

The paper says: for a sequence `0 ⟶ A ⟶ B ⟶ C` in an abelian category to be exact it is
necessary and sufficient that, for every object `X`, the sequence of abelian groups
`0 ⟶ Hom(X, A) ⟶ Hom(X, B) ⟶ Hom(X, C)` be exact; and there is a dual criterion for
`A ⟶ B ⟶ C ⟶ 0` to be exact.

mathlib states the exactness of `0 ⟶ A ⟶ B ⟶ C` for a short complex `S`, with `S.f : A ⟶ B` and
`S.g : B ⟶ C`, as `S.Exact ∧ Mono S.f`, and proves that it holds if and only if `S.f` is a
kernel of `S.g` (`CategoryTheory.ShortComplex.exact_and_mono_f_iff_f_is_kernel`). The group
`Hom(X, A)` is `(preadditiveCoyoneda.obj (op X)).obj A`, an object of `AddCommGrpCat`. mathlib
has no statement of the criterion with these groups; this file proves it, in three forms.

## Main declarations

* `Tohoku.exact_and_mono_f_iff_forall_preadditiveCoyoneda`: `S.Exact ∧ Mono S.f` if and only if,
  for every `X`, the image of `S` under `preadditiveCoyoneda.obj (op X)` is exact and its first
  morphism is a monomorphism of `AddCommGrpCat`.
* `Tohoku.exact_and_mono_f_iff_forall_hom`: the same criterion without the category of groups:
  for every `X`, composition with `S.f` is injective on `X ⟶ A`, and every `y : X ⟶ B` with
  `y ≫ S.g = 0` is `x ≫ S.f` for some `x : X ⟶ A`.
* `Tohoku.exists_exact_and_mono_iff_forall_hom`: the criterion for two morphisms `f : A ⟶ B` and
  `g : B ⟶ C` which are not assumed to have a zero composite.
* `Tohoku.exact_and_epi_g_iff_forall_preadditiveYoneda`, `Tohoku.exact_and_epi_g_iff_forall_hom`,
  `Tohoku.exists_exact_and_epi_iff_forall_hom`: the dual criterion for `A ⟶ B ⟶ C ⟶ 0`, with
  the groups `Hom(A, X)`, `Hom(B, X)` and `Hom(C, X)`.
* `Tohoku.preadditiveCoyoneda_obj_obj_eq`: the functors `preadditiveCoyoneda.obj (op A)` and
  `preadditiveYoneda.obj B` of the two criteria are the two curried forms of one bifunctor
  `Hom(A, B)`: they have the same group at each pair of objects (ledger row `TOHOKU-C1S4-R07`).

## The zero composite

A sequence `0 ⟶ A ⟶ B ⟶ C` of the paper is exact when it is exact at `A` and at `B`, and
exactness at `B`, the equation `Ker = Im` of subobjects of `B`, implies that the composite
`A ⟶ B ⟶ C` is zero. The paper's criterion does not presuppose that the composite is zero. A
`ShortComplex` carries the equation `S.f ≫ S.g = 0`, so the two statements for a short complex
only ask, on the side of the groups, that the kernel of `Hom(X, B) ⟶ Hom(X, C)` be contained in
the image of `Hom(X, A) ⟶ Hom(X, B)`: the other inclusion follows from the equation.

Without the equation the other inclusion is needed. The identity `B ⟶ B` taken twice has an
injective first map of groups and every `y` with `y ≫ 𝟙 B = 0` in the image of the first one,
but the sequence `0 ⟶ B ⟶ B ⟶ B` is not exact unless `B` is zero. With both inclusions, the
exactness of the sequence of groups for `X = A` gives the equation
(`comp_eq_zero_of_forall_hom_from`), and `exists_exact_and_mono_iff_forall_hom` is the criterion
of the paper for two morphisms without the equation.

## Direction

The morphism `Hom(X, A) ⟶ Hom(X, B)` is `x ↦ x ≫ S.f`: the functor
`preadditiveCoyoneda.obj (op X) : C ⥤ AddCommGrpCat` is covariant. The dual criterion uses the
contravariant functor `preadditiveYoneda.obj X : Cᵒᵖ ⥤ AddCommGrpCat`, applied to the short
complex `S.op` of `Cᵒᵖ`, whose first morphism is `S.g.op` and whose second is `S.f.op`. Its
image is `Hom(C, X) ⟶ Hom(B, X) ⟶ Hom(A, X)`, with the morphisms `z ↦ S.g ≫ z` and
`y ↦ S.f ≫ y`. The two statements without the category of groups display these composites, and
the examples at the end of the file check the four maps.

## Size, choice and computability

`C : Type u` has its morphisms in `Type v`, and the groups of morphisms are objects of
`AddCommGrpCat.{v}`. Every declaration is a proposition. The proofs use mathlib's chosen kernels
and cokernels and the homology of short complexes, so they depend on `Classical.choice`.
-/

@[expose] public section

namespace ProjectEpisteme.Tohoku

open CategoryTheory Limits Opposite

universe v u

/-! ## The bifunctor `Hom` -/

section Preadditive

variable {C : Type u} [Category.{v} C] [Preadditive C]

/-- The two curried forms of the bifunctor `Hom` of Tôhoku §1.4, p. 8, have the same group at
each pair of objects: the value at `B` of the covariant functor `Hom(A, −)`, which is
`preadditiveCoyoneda.obj (op A)`, is the value at `A` of the contravariant functor `Hom(−, B)`,
which is `preadditiveYoneda.obj B`. Both are the group `A ⟶ B`. This holds in every preadditive
category. -/
theorem preadditiveCoyoneda_obj_obj_eq (A B : C) :
    (preadditiveCoyoneda.obj (op A)).obj B = (preadditiveYoneda.obj B).obj (op A) :=
  rfl

end Preadditive

variable {C : Type u} [Category.{v} C] [Abelian C]

/-! ## The criterion for `0 ⟶ A ⟶ B ⟶ C` -/

/-- The criterion of Tôhoku §1.4, pp. 7–8, without the category of groups: for a short complex
`S` in an abelian category, the sequence `0 ⟶ S.X₁ ⟶ S.X₂ ⟶ S.X₃` is exact if and only if, for
every object `X`, composition with `S.f` is injective on the morphisms `X ⟶ S.X₁` and every
morphism `y : X ⟶ S.X₂` with `y ≫ S.g = 0` is `x ≫ S.f` for some `x : X ⟶ S.X₁`. The first
condition is the exactness of `0 ⟶ Hom(X, S.X₁) ⟶ Hom(X, S.X₂) ⟶ Hom(X, S.X₃)` at
`Hom(X, S.X₁)`. The second is its exactness at `Hom(X, S.X₂)`, given that the composite of the
two maps of groups is zero, which holds because `S.f ≫ S.g = 0`. -/
theorem exact_and_mono_f_iff_forall_hom (S : ShortComplex C) :
    (S.Exact ∧ Mono S.f) ↔ ∀ X : C,
      (∀ x x' : X ⟶ S.X₁, x ≫ S.f = x' ≫ S.f → x = x') ∧
        ∀ y : X ⟶ S.X₂, y ≫ S.g = 0 → ∃ x : X ⟶ S.X₁, x ≫ S.f = y := by
  constructor
  · rintro ⟨hS, _⟩ X
    exact ⟨fun x x' h => (cancel_mono S.f).1 h, fun y hy => hS.lift' y hy⟩
  · intro h
    refine ⟨?_, ⟨fun x x' hx => (h _).1 x x' hx⟩⟩
    rw [S.exact_iff_kernel_ι_comp_cokernel_π_zero]
    obtain ⟨x, hx⟩ := (h _).2 (kernel.ι S.g) (kernel.condition S.g)
    rw [← hx, Category.assoc, cokernel.condition, comp_zero]

/-- `TOHOKU-C1S4-R04` (Tôhoku §1.4, pp. 7–8).
A sequence `0 ⟶ A ⟶ B ⟶ C` in an abelian category is exact if and only if, for every object
`X`, the sequence of abelian groups `0 ⟶ Hom(X, A) ⟶ Hom(X, B) ⟶ Hom(X, C)` is exact. The
sequence is a short complex `S`, with `S.f : A ⟶ B` and `S.g : B ⟶ C`, and its exactness is
mathlib's `S.Exact ∧ Mono S.f`. The sequence of groups is the image of `S` under the functor
`preadditiveCoyoneda.obj (op X) : C ⥤ AddCommGrpCat`, and its exactness is stated in the same
way. A short complex carries the equation `S.f ≫ S.g = 0`, which the paper does not presuppose;
`exists_exact_and_mono_iff_forall_hom` is the criterion without it. The dual criterion, for
`A ⟶ B ⟶ C ⟶ 0`, is `exact_and_epi_g_iff_forall_preadditiveYoneda`. -/
theorem exact_and_mono_f_iff_forall_preadditiveCoyoneda (S : ShortComplex C) :
    (S.Exact ∧ Mono S.f) ↔ ∀ X : C,
      (S.map (preadditiveCoyoneda.obj (op X))).Exact ∧
        Mono ((preadditiveCoyoneda.obj (op X)).map S.f) := by
  rw [exact_and_mono_f_iff_forall_hom]
  refine forall_congr' fun X => ?_
  rw [ShortComplex.ab_exact_iff, AddCommGrpCat.mono_iff_injective, and_comm]
  exact Iff.rfl

/-- If, for two morphisms `f : A₁ ⟶ A₂` and `g : A₂ ⟶ A₃`, the image of
`Hom(A₁, A₁) ⟶ Hom(A₁, A₂)` is contained in the kernel of `Hom(A₁, A₂) ⟶ Hom(A₁, A₃)`, then
`f ≫ g = 0`. This is how the criterion of Tôhoku §1.4, pp. 7–8, gives the zero composite: the
sequence of groups for `X = A₁` is exact at `Hom(A₁, A₂)`. -/
theorem comp_eq_zero_of_forall_hom_from {A₁ A₂ A₃ : C} (f : A₁ ⟶ A₂) (g : A₂ ⟶ A₃)
    (h : ∀ y : A₁ ⟶ A₂, (∃ x : A₁ ⟶ A₁, x ≫ f = y) → y ≫ g = 0) : f ≫ g = 0 :=
  h f ⟨𝟙 A₁, Category.id_comp f⟩

/-- The criterion of Tôhoku §1.4, pp. 7–8, for two morphisms `f : A₁ ⟶ A₂` and `g : A₂ ⟶ A₃`
of an abelian category which are not assumed to have a zero composite: the sequence
`0 ⟶ A₁ ⟶ A₂ ⟶ A₃` is exact, that is, `f ≫ g = 0`, the short complex of `f` and `g` is exact
and `f` is a monomorphism, if and only if, for every object `X`, composition with `f` is
injective on the morphisms `X ⟶ A₁` and a morphism `y : X ⟶ A₂` satisfies `y ≫ g = 0` exactly
when it is `x ≫ f` for some `x : X ⟶ A₁`. The two conditions say that the sequence of groups
`0 ⟶ Hom(X, A₁) ⟶ Hom(X, A₂) ⟶ Hom(X, A₃)` is exact at `Hom(X, A₁)` and at `Hom(X, A₂)`. -/
theorem exists_exact_and_mono_iff_forall_hom {A₁ A₂ A₃ : C} (f : A₁ ⟶ A₂) (g : A₂ ⟶ A₃) :
    (∃ w : f ≫ g = 0, (ShortComplex.mk f g w).Exact ∧ Mono f) ↔ ∀ X : C,
      (∀ x x' : X ⟶ A₁, x ≫ f = x' ≫ f → x = x') ∧
        ∀ y : X ⟶ A₂, y ≫ g = 0 ↔ ∃ x : X ⟶ A₁, x ≫ f = y := by
  constructor
  · rintro ⟨w, hS⟩ X
    obtain ⟨h₁, h₂⟩ := (exact_and_mono_f_iff_forall_hom (ShortComplex.mk f g w)).1 hS X
    refine ⟨h₁, fun y => ⟨h₂ y, ?_⟩⟩
    rintro ⟨x, rfl⟩
    rw [Category.assoc, w, comp_zero]
  · intro h
    have w : f ≫ g = 0 := comp_eq_zero_of_forall_hom_from f g fun y => ((h A₁).2 y).2
    exact ⟨w, (exact_and_mono_f_iff_forall_hom (ShortComplex.mk f g w)).2
      fun X => ⟨(h X).1, fun y => ((h X).2 y).1⟩⟩

/-! ## The dual criterion, for `A ⟶ B ⟶ C ⟶ 0` -/

/-- The dual criterion of Tôhoku §1.4, p. 8, without the category of groups: for a short complex
`S` in an abelian category, the sequence `S.X₁ ⟶ S.X₂ ⟶ S.X₃ ⟶ 0` is exact if and only if, for
every object `X`, composition with `S.g` is injective on the morphisms `S.X₃ ⟶ X` and every
morphism `y : S.X₂ ⟶ X` with `S.f ≫ y = 0` is `S.g ≫ z` for some `z : S.X₃ ⟶ X`. The two
conditions are the exactness of `0 ⟶ Hom(S.X₃, X) ⟶ Hom(S.X₂, X) ⟶ Hom(S.X₁, X)` at
`Hom(S.X₃, X)` and, given that the composite of the two maps of groups is zero, at
`Hom(S.X₂, X)`. -/
theorem exact_and_epi_g_iff_forall_hom (S : ShortComplex C) :
    (S.Exact ∧ Epi S.g) ↔ ∀ X : C,
      (∀ z z' : S.X₃ ⟶ X, S.g ≫ z = S.g ≫ z' → z = z') ∧
        ∀ y : S.X₂ ⟶ X, S.f ≫ y = 0 → ∃ z : S.X₃ ⟶ X, S.g ≫ z = y := by
  constructor
  · rintro ⟨hS, _⟩ X
    exact ⟨fun z z' h => (cancel_epi S.g).1 h, fun y hy => hS.desc' y hy⟩
  · intro h
    refine ⟨?_, ⟨fun z z' hz => (h _).1 z z' hz⟩⟩
    rw [S.exact_iff_kernel_ι_comp_cokernel_π_zero]
    obtain ⟨z, hz⟩ := (h _).2 (cokernel.π S.f) (cokernel.condition S.f)
    rw [← hz, kernel.condition_assoc, zero_comp]

/-- The dual criterion of Tôhoku §1.4, p. 8: a sequence `A ⟶ B ⟶ C ⟶ 0` in an abelian category
is exact if and only if, for every object `X`, the sequence of abelian groups
`0 ⟶ Hom(C, X) ⟶ Hom(B, X) ⟶ Hom(A, X)` is exact. The sequence is a short complex `S`, and its
exactness is mathlib's `S.Exact ∧ Epi S.g`. The sequence of groups is the image of the short
complex `S.op` of `Cᵒᵖ` under the functor `preadditiveYoneda.obj X : Cᵒᵖ ⥤ AddCommGrpCat`; its
first morphism is the image of `S.g.op`. -/
theorem exact_and_epi_g_iff_forall_preadditiveYoneda (S : ShortComplex C) :
    (S.Exact ∧ Epi S.g) ↔ ∀ X : C,
      (S.op.map (preadditiveYoneda.obj X)).Exact ∧
        Mono ((preadditiveYoneda.obj X).map S.g.op) := by
  rw [exact_and_epi_g_iff_forall_hom]
  refine forall_congr' fun X => ?_
  rw [ShortComplex.ab_exact_iff, AddCommGrpCat.mono_iff_injective, and_comm]
  exact Iff.rfl

/-- If, for two morphisms `f : A₁ ⟶ A₂` and `g : A₂ ⟶ A₃`, the image of
`Hom(A₃, A₃) ⟶ Hom(A₂, A₃)` is contained in the kernel of `Hom(A₂, A₃) ⟶ Hom(A₁, A₃)`, then
`f ≫ g = 0`. This is how the dual criterion of Tôhoku §1.4, p. 8, gives the zero composite: the
sequence of groups for `X = A₃` is exact at `Hom(A₂, A₃)`. -/
theorem comp_eq_zero_of_forall_hom_to {A₁ A₂ A₃ : C} (f : A₁ ⟶ A₂) (g : A₂ ⟶ A₃)
    (h : ∀ y : A₂ ⟶ A₃, (∃ z : A₃ ⟶ A₃, g ≫ z = y) → f ≫ y = 0) : f ≫ g = 0 :=
  h g ⟨𝟙 A₃, Category.comp_id g⟩

/-- The dual criterion of Tôhoku §1.4, p. 8, for two morphisms `f : A₁ ⟶ A₂` and `g : A₂ ⟶ A₃`
of an abelian category which are not assumed to have a zero composite: the sequence
`A₁ ⟶ A₂ ⟶ A₃ ⟶ 0` is exact, that is, `f ≫ g = 0`, the short complex of `f` and `g` is exact
and `g` is an epimorphism, if and only if, for every object `X`, composition with `g` is
injective on the morphisms `A₃ ⟶ X` and a morphism `y : A₂ ⟶ X` satisfies `f ≫ y = 0` exactly
when it is `g ≫ z` for some `z : A₃ ⟶ X`. -/
theorem exists_exact_and_epi_iff_forall_hom {A₁ A₂ A₃ : C} (f : A₁ ⟶ A₂) (g : A₂ ⟶ A₃) :
    (∃ w : f ≫ g = 0, (ShortComplex.mk f g w).Exact ∧ Epi g) ↔ ∀ X : C,
      (∀ z z' : A₃ ⟶ X, g ≫ z = g ≫ z' → z = z') ∧
        ∀ y : A₂ ⟶ X, f ≫ y = 0 ↔ ∃ z : A₃ ⟶ X, g ≫ z = y := by
  constructor
  · rintro ⟨w, hS⟩ X
    obtain ⟨h₁, h₂⟩ := (exact_and_epi_g_iff_forall_hom (ShortComplex.mk f g w)).1 hS X
    refine ⟨h₁, fun y => ⟨h₂ y, ?_⟩⟩
    rintro ⟨z, rfl⟩
    rw [← Category.assoc, w, zero_comp]
  · intro h
    have w : f ≫ g = 0 := comp_eq_zero_of_forall_hom_to f g fun y => ((h A₃).2 y).2
    exact ⟨w, (exact_and_epi_g_iff_forall_hom (ShortComplex.mk f g w)).2
      fun X => ⟨(h X).1, fun y => ((h X).2 y).1⟩⟩

/-! ## The maps of groups -/

/-- The map `Hom(X, S.X₁) ⟶ Hom(X, S.X₂)` of the criterion is `x ↦ x ≫ S.f`. -/
example (S : ShortComplex C) (X : C) (x : X ⟶ S.X₁) :
    (preadditiveCoyoneda.obj (op X)).map S.f x = x ≫ S.f :=
  rfl

/-- The map `Hom(X, S.X₂) ⟶ Hom(X, S.X₃)` of the criterion is `y ↦ y ≫ S.g`. -/
example (S : ShortComplex C) (X : C) (y : X ⟶ S.X₂) :
    (S.map (preadditiveCoyoneda.obj (op X))).g y = y ≫ S.g :=
  rfl

/-- The map `Hom(S.X₃, X) ⟶ Hom(S.X₂, X)` of the dual criterion is `z ↦ S.g ≫ z`. -/
example (S : ShortComplex C) (X : C) (z : S.X₃ ⟶ X) :
    (preadditiveYoneda.obj X).map S.g.op z = S.g ≫ z :=
  rfl

/-- The map `Hom(S.X₂, X) ⟶ Hom(S.X₁, X)` of the dual criterion is `y ↦ S.f ≫ y`. -/
example (S : ShortComplex C) (X : C) (y : S.X₂ ⟶ X) :
    (S.op.map (preadditiveYoneda.obj X)).g y = S.f ≫ y :=
  rfl

/-! ## Axiom audit -/

/-- info: 'ProjectEpisteme.Tohoku.exact_and_mono_f_iff_forall_preadditiveCoyoneda' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms exact_and_mono_f_iff_forall_preadditiveCoyoneda

/-- info: 'ProjectEpisteme.Tohoku.exists_exact_and_mono_iff_forall_hom' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms exists_exact_and_mono_iff_forall_hom

/-- info: 'ProjectEpisteme.Tohoku.exact_and_epi_g_iff_forall_preadditiveYoneda' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms exact_and_epi_g_iff_forall_preadditiveYoneda

/-- info: 'ProjectEpisteme.Tohoku.exists_exact_and_epi_iff_forall_hom' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms exists_exact_and_epi_iff_forall_hom

end ProjectEpisteme.Tohoku
