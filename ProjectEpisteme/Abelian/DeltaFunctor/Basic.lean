/-
Copyright (c) 2026 Masahiko G. Yamada. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Algebra.Group.Subgroup.Basic
public import Mathlib.Algebra.Homology.ShortComplex.ShortExact
public import Mathlib.CategoryTheory.Preadditive.FunctorCategory

/-!
# δ-functors

Library layer of the Abelian track: the ∂-functors of Grothendieck's Tôhoku paper, their
morphisms, exactness and universality.

Source: A. Grothendieck, "Sur quelques points d'algèbre homologique", Tôhoku Math. J. 9 (1957),
in the English translation of M. Barr, "Some aspects of homological algebra", §2.1, pp. 20–21
(∂-functors, their morphisms, exact ∂-functors) and §2.2, p. 21 (universal ∂-functors). Ledger:
`docs/ledger/tohoku/TOHOKU.md`.

The source considers a system of additive functors `Tⁱ` in a range of degrees `a < i < b` from an
abelian category `C` to an additive category `C′`, covariant or contravariant, with a connecting
morphism that raises (∂-functor) or lowers (∂∗-functor) the degree. This file treats the
covariant ∂-functors in the degrees `i ≥ 0`, which are the ones of Proposition 2.2.1. The source
writes an exact sequence `0 ⟶ A′ ⟶ A ⟶ A″ ⟶ 0`; here it is a short complex
`S : ShortComplex C` with a proof of `S.ShortExact`, and `A′ = S.X₁`, `A = S.X₂`, `A″ = S.X₃`.
The target is a preadditive category: the definition does not use the finite biproducts of an
additive category.

## Main declarations

* `DeltaFunctor C D`: additive functors `T.obj n : C ⥤ D` for `n : ℕ` and connecting morphisms
  `T.δ hS n : (T.obj n).obj S.X₃ ⟶ (T.obj (n + 1)).obj S.X₁` for the short exact sequences,
  natural in the short exact sequence (axiom (i)) and such that the long sequence (2.1.1) is a
  complex (axiom (ii)).
* `DeltaFunctor.Hom` and `DeltaFunctor.category`: a morphism is a family of natural
  transformations that commutes with the connecting morphisms. Their addition is degreewise
  (`DeltaFunctor.preadditive`, `DeltaFunctor.add_app`).
* `DeltaFunctor.IsExact`: the long sequence (2.1.1) of every short exact sequence is exact at
  every term after `T⁰(A′)`, the first one.
* `DeltaFunctor.IsUniversal`: every natural transformation `T.obj 0 ⟶ T'.obj 0` to the
  component of degree 0 of a δ-functor `T'` is the component of degree 0 of a unique morphism
  `T ⟶ T'`.
* `DeltaFunctor.IsUniversal.existsUnique_iso`: an isomorphism between the components of degree 0
  of two universal δ-functors extends to a unique isomorphism of δ-functors.

## Size, choice and computability

For `C : Type u₁` with morphisms in `Type v₁` and `D : Type u₂` with morphisms in `Type v₂`,
`DeltaFunctor C D : Type (max u₁ u₂ v₁ v₂)` and its morphisms are in `Type (max u₁ v₂)`. In
`DeltaFunctor.IsUniversal` the δ-functor `T'` ranges over `DeltaFunctor C D` for the same `C`
and `D`. No definition is marked `noncomputable`, and no declaration of this file chooses
anything; the axioms it depends on come from mathlib's abelian categories and short complexes.
-/

@[expose] public section

namespace ProjectEpisteme

open CategoryTheory Limits

universe v₁ v₂ u₁ u₂

/-- `TOHOKU-C2S1-D01` (Tôhoku §2.1, p. 20).
A covariant δ-functor (∂-functor) in the degrees `n ≥ 0` from an abelian category `C` to a
preadditive category `D`: a system of additive functors `obj n : C ⥤ D` with, for every short
exact sequence `0 ⟶ A′ ⟶ A ⟶ A″ ⟶ 0` (a short complex `S` with `hS : S.ShortExact`) and every
`n`, a connecting morphism `δ hS n : Tⁿ(A″) ⟶ Tⁿ⁺¹(A′)`, subject to the axioms (i) and (ii). -/
structure DeltaFunctor (C : Type u₁) [Category.{v₁} C] [Abelian C]
    (D : Type u₂) [Category.{v₂} D] [Preadditive D] where
  /-- The functor `Tⁿ` of degree `n`. -/
  obj : ℕ → C ⥤ D
  /-- The functors `Tⁿ` are additive. -/
  additive : ∀ n : ℕ, (obj n).Additive := by infer_instance
  /-- The connecting morphism `∂ : Tⁿ(A″) ⟶ Tⁿ⁺¹(A′)` of a short exact sequence. -/
  δ : ∀ {S : ShortComplex C} (_ : S.ShortExact) (n : ℕ),
    (obj n).obj S.X₃ ⟶ (obj (n + 1)).obj S.X₁
  /-- Axiom (i): the connecting morphisms are natural in the short exact sequence. -/
  δ_naturality : ∀ {S S' : ShortComplex C} (hS : S.ShortExact) (hS' : S'.ShortExact)
    (φ : S ⟶ S') (n : ℕ),
    (obj n).map φ.τ₃ ≫ δ hS' n = δ hS n ≫ (obj (n + 1)).map φ.τ₁
  /-- Axiom (ii) at `Tⁿ(A″)`: the composite `Tⁿ(A) ⟶ Tⁿ(A″) ⟶ Tⁿ⁺¹(A′)` is zero. -/
  map_g_δ : ∀ {S : ShortComplex C} (hS : S.ShortExact) (n : ℕ), (obj n).map S.g ≫ δ hS n = 0
  /-- Axiom (ii) at `Tⁿ⁺¹(A′)`: the composite `Tⁿ(A″) ⟶ Tⁿ⁺¹(A′) ⟶ Tⁿ⁺¹(A)` is zero. -/
  δ_map_f : ∀ {S : ShortComplex C} (hS : S.ShortExact) (n : ℕ),
    δ hS n ≫ (obj (n + 1)).map S.f = 0

namespace DeltaFunctor

variable {C : Type u₁} [Category.{v₁} C] [Abelian C]

section Preadditive

variable {D : Type u₂} [Category.{v₂} D] [Preadditive D]

attribute [instance] additive
attribute [reassoc] δ_naturality
attribute [reassoc (attr := simp)] map_g_δ δ_map_f

/-- Axiom (ii) at `Tⁿ(A)`: the composite `Tⁿ(A′) ⟶ Tⁿ(A) ⟶ Tⁿ(A″)` is zero. It holds for
every additive functor. Tôhoku §2.1, pp. 20–21. -/
@[reassoc (attr := simp)]
theorem map_f_map_g (T : DeltaFunctor C D) (S : ShortComplex C) (n : ℕ) :
    (T.obj n).map S.f ≫ (T.obj n).map S.g = 0 := by
  rw [← Functor.map_comp, S.zero, Functor.map_zero]

/-- A morphism of δ-functors: a system of natural transformations `fⁿ : Tⁿ ⟶ T'ⁿ` that commutes
with the connecting morphisms. Tôhoku §2.1, p. 21. -/
@[ext]
structure Hom (T T' : DeltaFunctor C D) where
  /-- The natural transformation `fⁿ : Tⁿ ⟶ T'ⁿ` of degree `n`. -/
  app : ∀ n : ℕ, T.obj n ⟶ T'.obj n
  /-- The natural transformations commute with the connecting morphisms. -/
  comm : ∀ {S : ShortComplex C} (hS : S.ShortExact) (n : ℕ),
    (app n).app S.X₃ ≫ T'.δ hS n = T.δ hS n ≫ (app (n + 1)).app S.X₁

attribute [reassoc] Hom.comm

/-- `TOHOKU-C2S1-D03` (Tôhoku §2.1, p. 21).
The category of δ-functors from `C` to `D`. A morphism `T ⟶ T'` is a `DeltaFunctor.Hom`: a
system of natural transformations `fⁿ : Tⁿ ⟶ T'ⁿ` that commutes with the connecting morphisms.
Morphisms add and compose degree by degree. -/
instance category : Category (DeltaFunctor C D) where
  Hom := Hom
  id T := { app := fun n => 𝟙 (T.obj n), comm := by simp }
  comp f g :=
    { app := fun n => f.app n ≫ g.app n
      comm := fun hS n => by simp [g.comm hS n, f.comm_assoc hS n] }

/-- The identity morphism of a δ-functor is the identity natural transformation in every degree.
Tôhoku §2.1, p. 21. -/
@[simp]
theorem id_app (T : DeltaFunctor C D) (n : ℕ) : Hom.app (𝟙 T) n = 𝟙 (T.obj n) :=
  rfl

/-- Morphisms of δ-functors compose degree by degree. Tôhoku §2.1, p. 21. -/
@[reassoc (attr := simp)]
theorem comp_app {T T' T'' : DeltaFunctor C D} (f : T ⟶ T') (g : T' ⟶ T'') (n : ℕ) :
    (f ≫ g).app n = f.app n ≫ g.app n :=
  rfl

/-- Two morphisms of δ-functors are equal when their components are equal in every degree: a
morphism is the system of its components. Tôhoku §2.1, p. 21. -/
@[ext]
theorem hom_ext {T T' : DeltaFunctor C D} {f g : T ⟶ T'} (h : ∀ n : ℕ, f.app n = g.app n) :
    f = g :=
  Hom.ext (funext h)

/-- The families of natural transformations commuting with all connecting maps form an
additive subgroup under degreewise operations. -/
def compatibleFamilies (T T' : DeltaFunctor C D) :
    AddSubgroup (∀ n : ℕ, T.obj n ⟶ T'.obj n) where
  carrier := { a | ∀ {S : ShortComplex C} (hS : S.ShortExact) (n : ℕ),
    (a n).app S.X₃ ≫ T'.δ hS n = T.δ hS n ≫ (a (n + 1)).app S.X₁ }
  zero_mem' := by intro S hS n; simp
  add_mem' := by
    intro a b ha hb S hS n
    simp only [Pi.add_apply, NatTrans.app_add, Preadditive.add_comp, Preadditive.comp_add,
      ha hS n, hb hS n]
  neg_mem' := by
    intro a ha S hS n
    simp only [Pi.neg_apply, NatTrans.app_neg, Preadditive.neg_comp, Preadditive.comp_neg, ha hS n]

/-- Morphisms of δ-functors form abelian groups degree by degree (Tôhoku §2.1, p. 21). -/
instance preadditive : Preadditive (DeltaFunctor C D) where
  homGroup T T' :=
    let e : (T ⟶ T') ≃ compatibleFamilies T T' :=
      { toFun := fun f => ⟨f.app, f.comm⟩
        invFun := fun a => ⟨a.val, a.property⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    e.addCommGroup
  add_comp _ _ _ f g h := hom_ext fun n => Preadditive.add_comp _ _ _ (f.app n) (g.app n) (h.app n)
  comp_add _ _ _ f g h := hom_ext fun n => Preadditive.comp_add _ _ _ (f.app n) (g.app n) (h.app n)

@[simp]
theorem add_app {T T' : DeltaFunctor C D} (f g : T ⟶ T') (n : ℕ) :
    (f + g).app n = f.app n + g.app n := rfl

/-- `TOHOKU-C2S2-D01` (Tôhoku §2.2, p. 21).
A δ-functor `T` in the degrees `n ≥ 0` is universal if, for every δ-functor `T'`, every
natural transformation `f₀ : T⁰ ⟶ T'⁰` extends to a unique morphism of δ-functors `T ⟶ T'`
that reduces to `f₀` in degree 0. -/
def IsUniversal (T : DeltaFunctor C D) : Prop :=
  ∀ (T' : DeltaFunctor C D) (f₀ : T.obj 0 ⟶ T'.obj 0), ∃! f : T ⟶ T', f.app 0 = f₀

namespace IsUniversal

variable {T T' : DeltaFunctor C D}

/-- Two morphisms from a universal δ-functor are equal when their components of degree 0 are
equal. Tôhoku §2.2, p. 21. -/
theorem hom_ext (hT : T.IsUniversal) {f g : T ⟶ T'} (h : f.app 0 = g.app 0) : f = g :=
  (hT T' (g.app 0)).unique h rfl

/-- `TOHOKU-C2S2-R01` (Tôhoku §2.2, p. 21).
There is, up to unique isomorphism, at most one universal δ-functor with a given component
of degree 0: an isomorphism `e` between the components of degree 0 of two universal δ-functors
extends to a unique isomorphism of δ-functors that reduces to `e` in degree 0. -/
theorem existsUnique_iso (hT : T.IsUniversal) (hT' : T'.IsUniversal)
    (e : T.obj 0 ≅ T'.obj 0) : ∃! E : T ≅ T', E.hom.app 0 = e.hom := by
  obtain ⟨f, hf, -⟩ := hT T' e.hom
  obtain ⟨g, hg, -⟩ := hT' T e.inv
  refine ⟨⟨f, g, hT.hom_ext ?_, hT'.hom_ext ?_⟩, hf, fun E hE => ?_⟩
  · rw [comp_app, hf, hg, e.hom_inv_id, id_app]
  · rw [comp_app, hf, hg, e.inv_hom_id, id_app]
  · exact Iso.ext (hT.hom_ext (hE.trans hf.symm))

end IsUniversal

end Preadditive

section Abelian

variable {D : Type u₂} [Category.{v₂} D] [Abelian D]

/-- `TOHOKU-C2S1-D04` (Tôhoku §2.1, p. 21).
A δ-functor between abelian categories is exact if, for every short exact sequence
`0 ⟶ A′ ⟶ A ⟶ A″ ⟶ 0`, the long sequence (2.1.1)
`T⁰(A′) ⟶ T⁰(A) ⟶ T⁰(A″) ⟶ T¹(A′) ⟶ T¹(A) ⟶ ⋯` is exact. The sequence starts at `T⁰(A′)`, so
it is exact at every term after `T⁰(A′)`; the morphism `T⁰(A′) ⟶ T⁰(A)` need not be a
monomorphism. -/
structure IsExact (T : DeltaFunctor C D) : Prop where
  /-- The long sequence is exact at `Tⁿ(A)`. -/
  map_exact : ∀ {S : ShortComplex C} (_ : S.ShortExact) (n : ℕ), (S.map (T.obj n)).Exact
  /-- The long sequence is exact at `Tⁿ(A″)`. -/
  map_g_δ_exact : ∀ {S : ShortComplex C} (hS : S.ShortExact) (n : ℕ),
    (ShortComplex.mk ((T.obj n).map S.g) (T.δ hS n) (T.map_g_δ hS n)).Exact
  /-- The long sequence is exact at `Tⁿ⁺¹(A′)`. -/
  δ_map_f_exact : ∀ {S : ShortComplex C} (hS : S.ShortExact) (n : ℕ),
    (ShortComplex.mk (T.δ hS n) ((T.obj (n + 1)).map S.f) (T.δ_map_f hS n)).Exact

end Abelian

end DeltaFunctor

/-! ## Axiom audit -/

/-- info: 'ProjectEpisteme.DeltaFunctor.category' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms DeltaFunctor.category

/-- info: 'ProjectEpisteme.DeltaFunctor.preadditive' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms DeltaFunctor.preadditive

/-- info: 'ProjectEpisteme.DeltaFunctor.IsUniversal.existsUnique_iso' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms DeltaFunctor.IsUniversal.existsUnique_iso

end ProjectEpisteme
