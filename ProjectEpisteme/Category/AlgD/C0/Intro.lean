/-
Copyright (c) 2026 Masahiko G. Yamada. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.AlgebraicTopology.FundamentalGroupoid.FundamentalGroup
public import Mathlib.Algebra.Category.Grp.Basic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.CategoryTheory.Category.Cat
public import Mathlib.CategoryTheory.Category.Preorder
public import Mathlib.CategoryTheory.ConcreteCategory.EpiMono
public import Mathlib.CategoryTheory.Discrete.Basic
public import Mathlib.CategoryTheory.EssentiallySmall
public import Mathlib.CategoryTheory.Groupoid
public import Mathlib.CategoryTheory.IsoCat
public import Mathlib.CategoryTheory.Limits.Shapes.Equalizers
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.Cospan
public import Mathlib.CategoryTheory.SingleObj
public import Mathlib.Topology.Category.TopCat.Basic
public import ProjectEpisteme.Category.Basic.PointedTop

/-!
# alg-d, Chapter 0: 圏論とは何か (What is category theory)

Source: alg-d, 「全ての概念はKan拡張である」, Chapter 0, `intro.pdf`
(<https://alg-d.com/math/kan_extension/intro.pdf>), printed date 2026-03-30,
SHA-256 `0415d3f07bb499a69730019b32b643010a1c8ab75ab83b280cb58474fb304092`,
retrieved 2026-11-26. Ledger: `docs/ledger/algd/C0-INTRO.md`.

## Conventions

* A category is mathlib's `Category.{v} C` on `C : Type u`. mathlib indexes morphisms by their
  domain and codomain (`a ⟶ b`) instead of a global collection `Mor(C)` with `dom` and `cod`.
  The source composes as `g ∘ f`, mathlib as `f ≫ g`.
* `Set`, `Grp`, `Top` and `CAT` are `Type u`, `GrpCat.{u}`, `TopCat.{u}` and `Cat.{v, u}`;
  size is handled by universes, as the remark after 例 18 allows.
* The categories `0`, `1`, `2`, `3` are `Discrete PEmpty`, `Discrete PUnit`, `Fin 2` and `Fin 3`
  (例 19); sets, posets and monoids are categories through `Discrete`, `Preorder.smallCategory`
  and `SingleObj`. In `SingleObj M`, mathlib composes as `f ≫ g = g * f`, so the source's
  `g ∘ f` is `g * f`.
* An isomorphism of categories is `Functor.IsIso` or `IsoCat`; `Top∗` is the library-layer
  `PointedTopCat`.
-/

@[expose] public section

namespace ProjectEpisteme.AlgD.Intro

open CategoryTheory

universe w v v₁ v₂ u u₁ u₂

/-! ## 1. Categories and functors -/

/-- `ALGD-C0-INTRO-D01` (定義, p.2).
A category has objects and morphisms `f : a → b`, a composite `g ∘ f : a → c` of `f : a → b` and
`g : b → c`, associativity `(h ∘ g) ∘ f = h ∘ (g ∘ f)`, and identities `id_a` with `f ∘ id_a = f`
and `id_b ∘ f = f`: mathlib's `Category`, whose morphisms are indexed by domain and codomain. -/
theorem category_axioms (C : Type u) [Category.{v} C] :
    (∀ {a b c d : C} (f : a ⟶ b) (g : b ⟶ c) (h : c ⟶ d), (f ≫ g) ≫ h = f ≫ g ≫ h) ∧
      (∀ {a b : C} (f : a ⟶ b), 𝟙 a ≫ f = f) ∧ ∀ {a b : C} (f : a ⟶ b), f ≫ 𝟙 b = f :=
  ⟨fun f g h ↦ Category.assoc f g h, fun f ↦ Category.id_comp f, fun f ↦ Category.comp_id f⟩

/-- `ALGD-C0-INTRO-01` (例 1, p.3).
`Set`: sets and maps form a category, with composition of maps and identity maps. -/
theorem set_category :
    (∀ {X Y Z : Type u} (f : X ⟶ Y) (g : Y ⟶ Z) (x : X), (f ≫ g) x = g (f x)) ∧
      ∀ (X : Type u) (x : X), (𝟙 X : X ⟶ X) x = x :=
  ⟨fun _ _ _ ↦ rfl, fun _ _ ↦ rfl⟩

/-- `ALGD-C0-INTRO-02` (例 2, p.3).
`Grp`: groups and group homomorphisms form a category; identities are homomorphisms and composites
of homomorphisms are homomorphisms. -/
theorem grp_category :
    (∀ {G H K : GrpCat.{u}} (f : G ⟶ H) (g : H ⟶ K), (f ≫ g).hom = g.hom.comp f.hom) ∧
      ∀ G : GrpCat.{u}, (𝟙 G : G ⟶ G).hom = MonoidHom.id G :=
  ⟨fun _ _ ↦ rfl, fun _ ↦ rfl⟩

/-- `ALGD-C0-INTRO-03` (例 3, p.3).
`Top`: topological spaces and continuous maps form a category. -/
theorem top_category :
    (∀ {X Y Z : TopCat.{u}} (f : X ⟶ Y) (g : Y ⟶ Z), (f ≫ g).hom = g.hom.comp f.hom) ∧
      ∀ X : TopCat.{u}, (𝟙 X : X ⟶ X).hom = ContinuousMap.id X :=
  ⟨fun _ _ ↦ rfl, fun _ ↦ rfl⟩

/-- `ALGD-C0-INTRO-D02` (定義, p.3).
A functor `F : C → D` sends objects to objects and `f : a → b` to `F f : F a → F b`, with
`F(g ∘ f) = F g ∘ F f` and `F(id_a) = id_{F a}`: mathlib's `Functor`. -/
theorem functor_axioms {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D]
    (F : C ⥤ D) :
    (∀ {a b c : C} (f : a ⟶ b) (g : b ⟶ c), F.map (f ≫ g) = F.map f ≫ F.map g) ∧
      ∀ a : C, F.map (𝟙 a) = 𝟙 (F.obj a) :=
  ⟨fun f g ↦ F.map_comp f g, fun a ↦ F.map_id a⟩

/-- `ALGD-C0-INTRO-04` (例 4, p.4).
The forgetful functor `U : Grp → Set` sends a group to its underlying set and a homomorphism to
the same map. -/
theorem forget_grp :
    (∀ G : GrpCat.{u}, (forget GrpCat).obj G = G) ∧
      ∀ {G H : GrpCat.{u}} (f : G ⟶ H) (x : G), (forget GrpCat).map f x = f x :=
  ⟨fun _ ↦ rfl, fun _ _ ↦ rfl⟩

section Iso

variable {C : Type u} [Category.{v} C]

/-- `ALGD-C0-INTRO-D03` (定義, p.4).
(1) `f : a → b` is an isomorphism iff some `g : b → a` has `g ∘ f = id_a` and `f ∘ g = id_b`;
(2) `a ≅ b` iff an isomorphism `a → b` exists. -/
theorem isIso_iff {a b : C} :
    (∀ f : a ⟶ b, IsIso f ↔ ∃ g : b ⟶ a, f ≫ g = 𝟙 a ∧ g ≫ f = 𝟙 b) ∧
      (Nonempty (a ≅ b) ↔ ∃ f : a ⟶ b, IsIso f) :=
  ⟨fun _ ↦ ⟨fun h ↦ h.out, fun h ↦ ⟨h⟩⟩,
    ⟨fun ⟨e⟩ ↦ ⟨e.hom, inferInstance⟩, fun ⟨f, _⟩ ↦ ⟨asIso f⟩⟩⟩

/-- `ALGD-C0-INTRO-R01` (prose, p.5).
The inverse of an isomorphism is unique: if `g` and `g'` both satisfy `g ∘ f = id`, `f ∘ g = id`,
then `g = g'`, as for inverses in a group. -/
theorem inverse_unique {a b : C} {f : a ⟶ b} {g g' : b ⟶ a} (hg : f ≫ g = 𝟙 a ∧ g ≫ f = 𝟙 b)
    (hg' : f ≫ g' = 𝟙 a ∧ g' ≫ f = 𝟙 b) : g = g' := by
  calc g = g ≫ f ≫ g' := by rw [hg'.1, Category.comp_id]
    _ = g' := by rw [← Category.assoc, hg.2, Category.id_comp]

/-- `ALGD-C0-INTRO-D04` (prose, p.5).
The unique inverse of an isomorphism `f` is written `f⁻¹`: mathlib's `inv f`. -/
theorem inv_spec {a b : C} (f : a ⟶ b) [IsIso f] :
    f ≫ inv f = 𝟙 a ∧ inv f ≫ f = 𝟙 b ∧
      ∀ g : b ⟶ a, f ≫ g = 𝟙 a → g ≫ f = 𝟙 b → g = inv f :=
  ⟨IsIso.hom_inv_id f, IsIso.inv_hom_id f, fun _ h₁ h₂ ↦
    inverse_unique ⟨h₁, h₂⟩ ⟨IsIso.hom_inv_id f, IsIso.inv_hom_id f⟩⟩

end Iso

/-- `ALGD-C0-INTRO-05` (例 5, p.5).
In `Set` the isomorphisms are the bijections, and the inverse morphism is the inverse map. -/
theorem set_isIso_iff {X Y : Type u} (f : X ⟶ Y) :
    (IsIso f ↔ Function.Bijective f) ∧
      ∀ [IsIso f], (∀ y, f (inv f y) = y) ∧ ∀ x, inv f (f x) = x := by
  refine ⟨isIso_iff_bijective f, ⟨fun y ↦ ?_, fun x ↦ ?_⟩⟩
  · exact congrArg (fun φ : Y ⟶ Y ↦ φ y) (IsIso.inv_hom_id f)
  · exact congrArg (fun φ : X ⟶ X ↦ φ x) (IsIso.hom_inv_id f)

/-- `ALGD-C0-INTRO-06` (例 6, p.5).
In `Grp` the isomorphisms are the group isomorphisms: the isomorphisms `G ≅ H` correspond to the
group isomorphisms `G ≃* H`, and a homomorphism is an isomorphism iff it is bijective. -/
theorem grp_isIso_iff {G H : GrpCat.{u}} (f : G ⟶ H) :
    Nonempty ((G ≃* H) ≃ (G ≅ H)) ∧ (IsIso f ↔ Function.Bijective f) :=
  ⟨⟨mulEquivIsoGroupIso.toEquiv⟩, ConcreteCategory.isIso_iff_bijective f⟩

/-- `ALGD-C0-INTRO-07` (例 7, p.5).
In `Top` the isomorphisms are the homeomorphisms. -/
theorem top_isIso_iff {X Y : TopCat.{u}} (f : X ⟶ Y) :
    (IsIso f ↔ IsHomeomorph f) ∧ ∀ e : X ≃ₜ Y, IsIso (TopCat.isoOfHomeo e).hom :=
  ⟨TopCat.isIso_iff_isHomeomorph f, fun _ ↦ inferInstance⟩

/-- `ALGD-C0-INTRO-08` (命題 8, p.5).
A functor sends an isomorphism `f` to an isomorphism `F f`, with `(F f)⁻¹ = F(f⁻¹)`; so `a ≅ b`
implies `F a ≅ F b`. -/
theorem functor_map_isIso {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D]
    (F : C ⥤ D) :
    (∀ {a b : C} (f : a ⟶ b) [IsIso f], IsIso (F.map f) ∧ inv (F.map f) = F.map (inv f)) ∧
      ∀ {a b : C}, Nonempty (a ≅ b) → Nonempty (F.obj a ≅ F.obj b) :=
  ⟨fun f _ ↦ ⟨inferInstance, (F.map_inv f).symm⟩, fun h ↦ h.map F.mapIso⟩

/-- `ALGD-C0-INTRO-09` (例 9, p.5).
For groups `G ≅ G'`, the underlying sets are isomorphic: `U(G) ≅ U(G')`. -/
theorem forget_grp_iso {G G' : GrpCat.{u}} (h : Nonempty (G ≅ G')) :
    Nonempty ((forget GrpCat).obj G ≅ (forget GrpCat).obj G') :=
  (functor_map_isIso (forget GrpCat)).2 h

/-! ## 2. Examples of categories -/

/-- `ALGD-C0-INTRO-11` (例 11, p.6).
The empty category `0` has no objects and no morphisms. -/
theorem empty_category : IsEmpty (Discrete PEmpty.{u + 1}) :=
  ⟨fun x ↦ x.as.elim⟩

/-- `ALGD-C0-INTRO-12` (例 12, p.6).
The one-point category `1` has a single object `∗` whose only morphism is `id_∗`. -/
theorem punit_category :
    (∀ x y : Discrete PUnit.{u + 1}, x = y) ∧
      ∀ (x : Discrete PUnit.{u + 1}) (f : x ⟶ x), f = 𝟙 x :=
  ⟨fun _ _ ↦ Subsingleton.elim _ _, fun _ _ ↦ Subsingleton.elim _ _⟩

/-- `ALGD-C0-INTRO-13` (例 13, p.6).
The category `2` has two objects `0`, `1` and, besides the identities, a single morphism
`f : 0 → 1`: each hom-set has at most one element, `Hom(0, 1)` is inhabited and `Hom(1, 0)` is
empty. -/
theorem two_category :
    (∀ a b : Fin 2, Subsingleton (a ⟶ b)) ∧ Nonempty ((0 : Fin 2) ⟶ 1) ∧
      IsEmpty ((1 : Fin 2) ⟶ 0) :=
  ⟨fun _ _ ↦ inferInstance, ⟨homOfLE (by decide)⟩, ⟨fun f ↦ absurd (leOfHom f) (by decide)⟩⟩

/-- `ALGD-C0-INTRO-14` (例 14, p.7).
The category `3` has three objects `0`, `1`, `2` and, besides the identities, exactly
`f : 0 → 1`, `g : 1 → 2` and `g ∘ f : 0 → 2`. -/
theorem three_category :
    (∀ a b : Fin 3, Subsingleton (a ⟶ b)) ∧ (∀ a b : Fin 3, Nonempty (a ⟶ b) ↔ a ≤ b) ∧
      (homOfLE (by decide) : (0 : Fin 3) ⟶ 1) ≫ (homOfLE (by decide) : (1 : Fin 3) ⟶ 2) =
        homOfLE (by decide) :=
  ⟨fun _ _ ↦ inferInstance, fun _ _ ↦ ⟨fun ⟨f⟩ ↦ leOfHom f, fun h ↦ ⟨homOfLE h⟩⟩, rfl⟩

/-- `ALGD-C0-INTRO-15` (例 15, p.7).
The parallel pair `a ⇉ b` (non-identity morphisms `f, g : a → b`) and the cospan `· → · ← ·`
(non-identity morphisms `f : a → b`, `g : c → b`) are categories: mathlib's
`WalkingParallelPair` and `WalkingCospan`. -/
theorem parallelPair_cospan :
    (∀ f : Limits.WalkingParallelPair.zero ⟶ Limits.WalkingParallelPair.one,
        f = .left ∨ f = .right) ∧ Limits.WalkingParallelPairHom.left ≠ .right ∧
      IsEmpty (Limits.WalkingParallelPair.one ⟶ Limits.WalkingParallelPair.zero) ∧
      Nonempty (Limits.WalkingCospan.left ⟶ Limits.WalkingCospan.one) ∧
      Nonempty (Limits.WalkingCospan.right ⟶ Limits.WalkingCospan.one) ∧
      IsEmpty (Limits.WalkingCospan.left ⟶ Limits.WalkingCospan.right) ∧
      IsEmpty (Limits.WalkingCospan.one ⟶ Limits.WalkingCospan.left) := by
  refine ⟨fun f ↦ ?_, fun h ↦ (by cases h), ⟨fun f ↦ (by cases f)⟩,
    ⟨Limits.WidePullbackShape.Hom.term _⟩, ⟨Limits.WidePullbackShape.Hom.term _⟩,
    ⟨fun f ↦ (by cases f)⟩, ⟨fun f ↦ (by cases f)⟩⟩
  cases f
  · exact Or.inl rfl
  · exact Or.inr rfl

/-- `ALGD-C0-INTRO-16` (例 16, p.7).
For a set `X`, the discrete category has the elements of `X` as objects and only identities. -/
theorem discrete_category (X : Type u) :
    Nonempty (Discrete X ≃ X) ∧ ∀ {a b : Discrete X} (f : a ⟶ b), ∃ h : a = b, f = eqToHom h :=
  ⟨⟨⟨Discrete.as, Discrete.mk, fun _ ↦ rfl, fun _ ↦ rfl⟩⟩, fun f ↦ ⟨Discrete.ext (Discrete.eq_of_hom f), Subsingleton.elim _ _⟩⟩

/-! ### Preorders as categories -/

/-- A type with a category structure in which hom-sets have at most one element, preordered by
`a ≤ b` iff there is a morphism `a → b`. -/
def ThinPreorder (C : Type u) : Type u := C

instance (C : Type u) [Category.{v} C] : Preorder (ThinPreorder C) where
  le a b := Nonempty ((show C from a) ⟶ (show C from b))
  le_refl a := ⟨𝟙 (show C from a)⟩
  le_trans _ _ _ := fun ⟨f⟩ ⟨g⟩ ↦ ⟨f ≫ g⟩

/-- The identity on objects, from a category to its preorder of nonempty hom-sets. -/
def toThinPreorder (C : Type u) [Category.{v} C] : C ⥤ ThinPreorder C where
  obj a := a
  map f := homOfLE ⟨f⟩

/-- `ALGD-C0-INTRO-17` (例 17, pp.7–8).
A poset is a category with `Hom(a, b) = {f_{ab}}` if `a ≤ b` and `∅` otherwise, `id_a = f_{aa}`
and `f_{bc} ∘ f_{ab} = f_{ac}`. Conversely, a category with at most one morphism between any two
objects is a preorder (`a R b` iff `Hom(a, b)` is nonempty), and the category is isomorphic to
the category of that preorder. -/
theorem preorder_category :
    (∀ (X : Type u) [Preorder X] (a b : X), (Nonempty (a ⟶ b) ↔ a ≤ b) ∧ Subsingleton (a ⟶ b)) ∧
      ∀ (C : Type u) [Category.{v} C], (∀ a b : C, Subsingleton (a ⟶ b)) →
        (toThinPreorder C).IsIso := by
  refine ⟨fun X _ a b ↦ ⟨⟨fun ⟨f⟩ ↦ leOfHom f, fun h ↦ ⟨homOfLE h⟩⟩, inferInstance⟩,
    fun C _ hC ↦ ?_⟩
  exact { faithful := ⟨fun {_ _} f g _ ↦ (hC _ _).elim f g⟩
          full := ⟨fun {_ _} g ↦ ⟨(leOfHom g).some, Subsingleton.elim _ _⟩⟩
          bijective_obj := Function.bijective_id }

/-- `ALGD-C0-INTRO-18` (例 18, p.8).
`CAT`: categories and functors form a category, with composite functor `(G ∘ F)(a) = G(F(a))`,
`(G ∘ F)(f) = G(F(f))` and identity functor `id_C`. Here `CAT` is `Cat.{v, u}`, the categories
with objects in `Type u` and morphisms in `Type v`. -/
theorem cat_category :
    (∀ {C D E : Cat.{v, u}} (F : C ⟶ D) (G : D ⟶ E), (F ≫ G).toFunctor = F.toFunctor ⋙ G.toFunctor) ∧
      (∀ C : Cat.{v, u}, (𝟙 C : C ⟶ C).toFunctor = 𝟭 C) ∧
      (∀ {C D E : Cat.{v, u}} (F : C ⟶ D) (G : D ⟶ E) (a : C),
        (F ≫ G).toFunctor.obj a = G.toFunctor.obj (F.toFunctor.obj a)) :=
  ⟨fun _ _ ↦ rfl, fun _ ↦ rfl, fun _ _ _ ↦ rfl⟩

/-- `ALGD-C0-INTRO-D05` (prose, p.9).
Categories `C` and `D` are isomorphic, `C ≅ D`, iff they are isomorphic in `CAT`, that is, iff
there are functors `F : C → D` and `G : D → C` with `GF = id_C` and `FG = id_D`. -/
theorem cat_iso_iff (C D : Cat.{v, u}) :
    Nonempty (C ≅ D) ↔ ∃ (F : C ⥤ D) (G : D ⥤ C), F ⋙ G = 𝟭 C ∧ G ⋙ F = 𝟭 D := by
  constructor
  · rintro ⟨e⟩
    exact ⟨e.hom.toFunctor, e.inv.toFunctor, congrArg Cat.Hom.toFunctor e.hom_inv_id,
      congrArg Cat.Hom.toFunctor e.inv_hom_id⟩
  · rintro ⟨F, G, h₁, h₂⟩
    exact ⟨⟨F.toCatHom, G.toCatHom, congrArg Functor.toCatHom h₁,
      congrArg Functor.toCatHom h₂⟩⟩

/-- `ALGD-C0-INTRO-19` (例 19, p.9).
The von Neumann naturals `n = {0, …, n − 1}` are posets, hence categories (`Fin n`); `0` and `1`
are isomorphic to the categories `0` and `1` of 例 11 and 例 12, and `2`, `3` are the categories of
例 13 and 例 14. -/
theorem fin_categories :
    (Functor.empty (Fin 0) : Discrete PEmpty.{1} ⥤ Fin 0).IsIso ∧
      (Functor.star (Fin 1)).IsIso := by
  refine ⟨{ faithful := ⟨fun {x} ↦ x.as.elim⟩
            full := ⟨fun {x} ↦ x.as.elim⟩
            bijective_obj := ⟨fun x ↦ x.as.elim, fun y ↦ y.elim0⟩ },
          { faithful := ⟨fun {_ _} _ _ _ ↦ Subsingleton.elim _ _⟩
            full := ⟨fun {_ _} _ ↦ ⟨homOfLE (le_of_eq (Subsingleton.elim _ _)),
              Subsingleton.elim _ _⟩⟩
            bijective_obj := ⟨fun _ _ _ ↦ Subsingleton.elim _ _,
              fun _ ↦ ⟨0, Subsingleton.elim _ _⟩⟩ }⟩

/-! ### Monoids as categories -/

section Monoid

variable (M : Type u) [Monoid M]

/-- `ALGD-C0-INTRO-20` (例 20, pp.9–10).
A monoid `M` is a category with one object `∗`, `Hom(∗, ∗) = M`, composition the product of `M`
(`g ∘ f = g · f`) and `id_∗ = 1`. Conversely a one-object category `C` gives the monoid
`Hom(∗, ∗)` (`End ∗`), and `C` is isomorphic to that monoid regarded as a category. -/
theorem monoid_category :
    (∀ (f g : SingleObj.star M ⟶ SingleObj.star M), f ≫ g = g * f) ∧
      𝟙 (SingleObj.star M) = (1 : M) ∧
      ∀ (C : Type u) [Category.{v} C] (x : C), (∀ y : C, y = x) →
        ({ obj _ := x, map f := f.asHom, map_id _ := rfl, map_comp _ _ := rfl } :
            SingleObj (End x) ⥤ C).IsIso := by
  refine ⟨fun _ _ ↦ rfl, rfl, fun C _ x hx ↦ ?_⟩
  exact { faithful := ⟨fun {_ _} f g h ↦ by cases f; cases g; exact congrArg End.of h⟩
          full := ⟨fun {_ _} g ↦ ⟨End.of (eqToHom (hx _).symm ≫ g ≫ eqToHom (hx _)), by
            change eqToHom _ ≫ g ≫ eqToHom _ = g
            simp⟩⟩
          bijective_obj := ⟨fun _ _ _ ↦ rfl, fun y ↦ ⟨SingleObj.star _, (hx y).symm⟩⟩ }

/-- `ALGD-C0-INTRO-R02` (prose, p.10).
Regarding a monoid `M` as a one-object category, a morphism `m` is an isomorphism iff `m` has an
inverse in `M`; hence a group is a one-object category in which every morphism is an
isomorphism. -/
theorem monoid_isIso_iff :
    (∀ m : SingleObj.star M ⟶ SingleObj.star M, IsIso m ↔ IsUnit (show M from m)) ∧
      ∀ (G : Type u) [Group G], IsGroupoid (SingleObj G) := by
  refine ⟨fun m ↦ ⟨fun ⟨g, h₁, h₂⟩ ↦ ⟨⟨m, g, h₂, h₁⟩, rfl⟩, fun ⟨u, hu⟩ ↦ ⟨u⁻¹.1, ?_, ?_⟩⟩,
    fun G _ ↦ inferInstance⟩
  · change (u⁻¹ : Mˣ).1 * (show M from m) = 1
    rw [← hu, Units.inv_mul]
  · change (show M from m) * (u⁻¹ : Mˣ).1 = 1
    rw [← hu, Units.mul_inv]

end Monoid

/-- `ALGD-C0-INTRO-D06` (remark, p.10).
A category is locally small when all its hom-sets are sets: mathlib's `LocallySmall.{w}`. Every
`Category.{v} C` is locally small relative to the universe `v` of its hom-types. -/
theorem locallySmall_iff (C : Type u) [Category.{v} C] :
    LocallySmall.{w} C ↔ ∀ a b : C, Small.{w} (a ⟶ b) :=
  ⟨fun h ↦ h.hom_small, fun h ↦ ⟨h⟩⟩

/-! ### Pointed spaces and the fundamental group -/

/-- The fundamental group as a functor `π₁ : Top∗ → Grp`, `⟨X, x⟩ ↦ π₁(X, x)`, sending a map
`f` to the induced homomorphism `π₁(X, x) → π₁(Y, f(x)) = π₁(Y, y)`. -/
noncomputable def pi1Functor : PointedTopCat.{u} ⥤ GrpCat.{u} where
  obj X := GrpCat.of (FundamentalGroup X.carrier X.point)
  map f := GrpCat.ofHom (FundamentalGroup.mapOfEq f.hom.hom f.map_point)
  map_id X := by
    ext p
    rw [GrpCat.hom_ofHom, FundamentalGroup.mapOfEq_apply]
    rcases p with ⟨⟨q⟩⟩
    rfl
  map_comp f g := by
    ext p
    simp only [GrpCat.hom_comp, GrpCat.hom_ofHom, MonoidHom.coe_comp, Function.comp_apply,
      FundamentalGroup.mapOfEq_apply]
    rcases p with ⟨⟨q⟩⟩
    rfl

/-- `ALGD-C0-INTRO-10` (例 10, p.5).
`Top∗` has the pointed spaces `⟨X, x⟩` as objects and the continuous maps with `f(x) = y` as
morphisms. The fundamental group is a functor `π₁ : Top∗ → Grp`, so `π₁(g ∘ f) = π₁(g) ∘ π₁(f)`
and `π₁(id) = id`; by 命題 8 a homeomorphism `f` gives `π₁(X, x) ≅ π₁(Y, f(x))`. -/
theorem pi1_functor :
    (∀ {X Y : PointedTopCat.{u}} (f : X ⟶ Y), f.hom X.point = Y.point) ∧
      (∀ {X Y Z : PointedTopCat.{u}} (f : X ⟶ Y) (g : Y ⟶ Z),
        pi1Functor.map (f ≫ g) = pi1Functor.map f ≫ pi1Functor.map g) ∧
      (∀ X : PointedTopCat.{u}, pi1Functor.map (𝟙 X) = 𝟙 _) ∧
      ∀ {X Y : PointedTopCat.{u}}, Nonempty (X ≅ Y) →
        Nonempty (FundamentalGroup X.carrier X.point ≃* FundamentalGroup Y.carrier Y.point) :=
  ⟨fun f ↦ f.map_point, fun f g ↦ pi1Functor.map_comp f g, fun X ↦ pi1Functor.map_id X,
    fun ⟨e⟩ ↦ ⟨(pi1Functor.mapIso e).groupIsoToMulEquiv⟩⟩

/-! ## 3. Examples of functors -/

/-- `ALGD-C0-INTRO-21` (例 21, pp.10–11).
The power set with direct images, `F(X) = P(X)` and `F f(S) = {f(a) | a ∈ S}`, is a functor
`Set → Set`. -/
def powersetFunctor : Type u ⥤ Type u where
  obj X := Set X
  map f := TypeCat.ofHom (Set.image f)
  map_id X := by
    ext S x
    simp
  map_comp f g := by
    ext S x
    simp

/-- `ALGD-C0-INTRO-22` (例 22, p.11).
For sets `X`, `Y` regarded as discrete categories, functors `X → Y` are the same as maps
`X → Y`. -/
def discreteFunctorEquiv (X : Type u) (Y : Type v) : (Discrete X ⥤ Discrete Y) ≃ (X → Y) where
  toFun F x := (F.obj ⟨x⟩).as
  invFun g := Discrete.functor fun x ↦ ⟨g x⟩
  left_inv _ := CategoryTheory.Functor.ext (fun _ ↦ rfl) fun _ _ _ ↦ Subsingleton.elim _ _
  right_inv _ := rfl

/-- `ALGD-C0-INTRO-23` (例 23, p.11).
For posets `X`, `Y` regarded as categories, a functor satisfies `a ≤ b ⇒ F a ≤ F b`, and
functors `X → Y` are the same as order-preserving maps. In particular functors `ℕ → ℝ` are the
monotone increasing real sequences. -/
theorem poset_functors (X : Type u) [Preorder X] (Y : Type v) [Preorder Y] :
    (∀ (F : X ⥤ Y) {a b : X}, a ≤ b → F.obj a ≤ F.obj b) ∧ Nonempty ((X →o Y) ≃ (X ⥤ Y)) ∧
      Nonempty ((ℕ ⥤ ℝ) ≃ {x : ℕ → ℝ // Monotone x}) :=
  ⟨fun F _ _ h ↦ F.monotone h, ⟨OrderHom.equivFunctor⟩,
    ⟨OrderHom.equivFunctor.symm.trans
      { toFun := fun f ↦ ⟨f, f.monotone⟩, invFun := fun x ↦ ⟨x.1, x.2⟩,
        left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }⟩⟩

/-- `ALGD-C0-INTRO-24` (例 24, p.11).
For monoids `M`, `N` regarded as categories, functors `M → N` are the monoid homomorphisms. -/
theorem monoid_functors (M : Type u) [Monoid M] (N : Type v) [Monoid N] :
    Nonempty ((M →* N) ≃ (SingleObj M ⥤ SingleObj N)) ∧
      ∀ (f : M →* N) (m : M), (SingleObj.mapHom M N f).map (show SingleObj.star M ⟶ SingleObj.star M from m) =
        (f m : N) :=
  ⟨⟨SingleObj.mapHom M N⟩, fun _ _ ↦ rfl⟩

section MSets

variable (M : Type u) [Monoid M]

/-- A left `M`-set as a functor `M → Set`. -/
abbrev actionFunctor (X : Type u) [MulAction M X] : SingleObj M ⥤ Type u where
  obj _ := X
  map m := TypeCat.ofHom fun x ↦ (show M from m) • x
  map_id _ := by
    ext x
    exact one_smul M x
  map_comp f g := by
    ext x
    exact mul_smul (show M from g) (show M from f) x

/-- `ALGD-C0-INTRO-25` (例 25, pp.11–12).
For a monoid `M` regarded as a category and a functor `F : M → Set`, `X = F(∗)` with
`m x := (F m)(x)` is a left `M`-set: `(mn)x = m(nx)` and `ex = x`. Conversely a left `M`-set
defines such a functor, whose induced action is the given one. -/
theorem functor_leftAction :
    (∀ (F : SingleObj M ⥤ Type u) (m n : M) (x : F.obj (SingleObj.star M)),
        F.map (show SingleObj.star M ⟶ SingleObj.star M from m * n) x =
          F.map (show SingleObj.star M ⟶ SingleObj.star M from m)
            (F.map (show SingleObj.star M ⟶ SingleObj.star M from n) x) ∧
        F.map (𝟙 (SingleObj.star M)) x = x) ∧
      ∀ (X : Type u) [MulAction M X] (m : M) (x : X),
        (actionFunctor M X).map (show SingleObj.star M ⟶ SingleObj.star M from m) x = m • x := by
  refine ⟨fun F m n x ↦ ⟨?_, ?_⟩, fun _ _ _ _ ↦ rfl⟩
  · exact congrArg (fun φ : F.obj (SingleObj.star M) ⟶ F.obj (SingleObj.star M) ↦ φ x)
      (F.map_comp (X := SingleObj.star M) (Y := SingleObj.star M) (Z := SingleObj.star M) n m)
  · exact congrArg (fun φ : F.obj (SingleObj.star M) ⟶ F.obj (SingleObj.star M) ↦ φ x)
      (F.map_id _)

/-- A right `M`-set (an action of `Mᵐᵒᵖ`) as a functor `M^op → Set`. -/
abbrev rightActionFunctor (X : Type u) [MulAction Mᵐᵒᵖ X] : (SingleObj M)ᵒᵖ ⥤ Type u where
  obj _ := X
  map f := TypeCat.ofHom fun x ↦ MulOpposite.op (show M from f.unop) • x
  map_id _ := by
    ext x
    exact one_smul Mᵐᵒᵖ x
  map_comp f g := by
    ext x
    exact mul_smul (MulOpposite.op (show M from g.unop)) (MulOpposite.op (show M from f.unop)) x

/-- `ALGD-C0-INTRO-31` (例 31, p.14).
Functors `M^op → Set` are the right `M`-sets: for `F : M^op → Set`, `x m := (F m^op)(x)` satisfies
`x(mn) = (xm)n` and `x1 = x`; conversely a right `M`-set (an action of `Mᵐᵒᵖ`) defines a functor
`M^op → Set` (`rightActionFunctor`) whose induced action is the given one. -/
theorem functor_rightAction :
    (∀ (X : Type u) [MulAction Mᵐᵒᵖ X] (m : M) (x : X),
      (rightActionFunctor M X).map (show SingleObj.star M ⟶ SingleObj.star M from m).op x =
        MulOpposite.op m • x) ∧
    ∀ (F : (SingleObj M)ᵒᵖ ⥤ Type u) (m n : M) (x : F.obj (Opposite.op (SingleObj.star M))),
      F.map (show SingleObj.star M ⟶ SingleObj.star M from m * n).op x =
        F.map (show SingleObj.star M ⟶ SingleObj.star M from n).op
          (F.map (show SingleObj.star M ⟶ SingleObj.star M from m).op x) ∧
      F.map (𝟙 (Opposite.op (SingleObj.star M))) x = x := by
  refine ⟨fun _ _ _ _ ↦ rfl, fun F m n x ↦ ?_⟩
  refine ⟨?_, congrArg (fun φ : F.obj (Opposite.op (SingleObj.star M)) ⟶
    F.obj (Opposite.op (SingleObj.star M)) ↦ φ x) (F.map_id _)⟩
  exact congrArg (fun φ : F.obj (Opposite.op (SingleObj.star M)) ⟶
    F.obj (Opposite.op (SingleObj.star M)) ↦ φ x) (F.map_comp
    (show SingleObj.star M ⟶ SingleObj.star M from m).op (show SingleObj.star M ⟶ SingleObj.star M from n).op)

end MSets

/-! ### Contravariant functors and opposite categories -/

/-- `ALGD-C0-INTRO-D07` (定義, p.12).
A contravariant functor `F : C → D` sends `f : a → b` to `F f : F b → F a`, with
`F(g ∘ f) = F f ∘ F g` and `F(id_a) = id_{F a}`. -/
structure ContravariantFunctor (C : Type u₁) [Category.{v₁} C] (D : Type u₂)
    [Category.{v₂} D] where
  /-- The object map. -/
  obj : C → D
  /-- The morphism map, reversing arrows. -/
  map : ∀ {a b : C}, (a ⟶ b) → (obj b ⟶ obj a)
  /-- `F(g ∘ f) = F f ∘ F g`. -/
  map_comp : ∀ {a b c : C} (f : a ⟶ b) (g : b ⟶ c), map (f ≫ g) = map g ≫ map f
  /-- `F(id_a) = id_{F a}`. -/
  map_id : ∀ a : C, map (𝟙 a) = 𝟙 (obj a)

/-- `ALGD-C0-INTRO-26` (例 26, p.12).
`F(X)` = the continuous maps `X → ℂ`, with `F f(g) = g ∘ f`, is a contravariant functor
`Top → Set`: it reverses arrows, `F(g ∘ f) = F f ∘ F g` and `F(id) = id`. -/
noncomputable def continuousFunctions : ContravariantFunctor TopCat.{0} (Type) where
  obj X := C(X, ℂ)
  map f := TypeCat.ofHom fun g ↦ g.comp f.hom
  map_comp _ _ := rfl
  map_id _ := rfl

/-- `ALGD-C0-INTRO-27` (例 27, p.12).
The power set with preimages, `F(X) = P(X)` and `F f(S) = f⁻¹(S)`, is a contravariant functor
`Set → Set`. -/
def preimageFunctor : ContravariantFunctor (Type u) (Type u) where
  obj X := Set X
  map f := TypeCat.ofHom (Set.preimage f)
  map_comp _ _ := rfl
  map_id _ := rfl

/-- `ALGD-C0-INTRO-D08` (定義, p.13).
The opposite category `C^op` has an object `a^op` for each `a` and a morphism `f^op : b^op → a^op`
for each `f : a → b`, with `g^op ∘ f^op = (f ∘ g)^op` and `id_{a^op} = (id_a)^op`: mathlib's
`Cᵒᵖ`. -/
theorem opposite_category (C : Type u) [Category.{v} C] :
    (∀ {a b c : C} (f : a ⟶ b) (g : b ⟶ c), g.op ≫ f.op = (f ≫ g).op) ∧
      (∀ a : C, 𝟙 (Opposite.op a) = (𝟙 a).op) ∧
      ∀ {a b : C}, Function.Bijective (Quiver.Hom.op : (a ⟶ b) → (Opposite.op b ⟶ Opposite.op a)) :=
  ⟨fun _ _ ↦ rfl, fun _ ↦ rfl, ⟨Quiver.Hom.op_inj, fun g ↦ ⟨g.unop, rfl⟩⟩⟩

namespace ContravariantFunctor

variable {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D]

/-- A contravariant functor as a functor `C^op → D`. -/
def toFunctor (F : ContravariantFunctor C D) : Cᵒᵖ ⥤ D where
  obj a := F.obj a.unop
  map f := F.map f.unop
  map_id a := F.map_id a.unop
  map_comp f g := F.map_comp g.unop f.unop

/-- A functor `C^op → D` as a contravariant functor. -/
def ofFunctor (F : Cᵒᵖ ⥤ D) : ContravariantFunctor C D where
  obj a := F.obj (Opposite.op a)
  map f := F.map f.op
  map_comp f g := F.map_comp g.op f.op
  map_id a := F.map_id (Opposite.op a)

end ContravariantFunctor

/-- `ALGD-C0-INTRO-R03` (prose, p.13).
A contravariant functor `C → D` is the same as a functor `C^op → D`. -/
def contravariantEquiv (C : Type u₁) [Category.{v₁} C] (D : Type u₂) [Category.{v₂} D] :
    ContravariantFunctor C D ≃ (Cᵒᵖ ⥤ D) where
  toFun F := F.toFunctor
  invFun F := ContravariantFunctor.ofFunctor F
  left_inv _ := rfl
  right_inv _ := rfl

/-- `ALGD-C0-INTRO-28` (例 28, p.13).
For a poset `⟨X, ≤⟩` regarded as a category `C`, `C^op` is isomorphic to the category of the poset
`⟨X, ≥⟩` (mathlib's `Xᵒᵈ`). -/
theorem orderDual_isIso (X : Type u) [Preorder X] :
    (orderDualEquivalence X).functor.IsIso where
  faithful := (orderDualEquivalence X).faithful_functor
  full := (orderDualEquivalence X).full_functor
  bijective_obj := Function.bijective_iff_has_inverse.mpr
    ⟨(orderDualEquivalence X).inverse.obj, fun _ ↦ rfl, fun _ ↦ rfl⟩

/-- `ALGD-C0-INTRO-29` (例 29, p.13).
Functors `ℕ^op → ℝ` are the same as monotone decreasing real sequences. -/
def natOpFunctorEquiv : (ℕᵒᵖ ⥤ ℝ) ≃ {x : ℕ → ℝ // Antitone x} where
  toFun F := ⟨fun n ↦ F.obj (Opposite.op n), fun _ _ h ↦ (F.map (homOfLE h).op).le⟩
  invFun x :=
    { obj n := x.1 n.unop
      map f := homOfLE (x.2 (leOfHom f.unop)) }
  left_inv F := CategoryTheory.Functor.ext (fun _ ↦ rfl) fun _ _ _ ↦ Subsingleton.elim _ _
  right_inv _ := rfl

/-- `ALGD-C0-INTRO-30` (例 30, p.14).
For a group `G` regarded as a category `C`, `C^op` is the opposite group `Gᵐᵒᵖ` regarded as a
category: the comparison functor is an isomorphism of categories (in fact for any monoid). -/
theorem singleObj_op_isIso (G : Type u) [Monoid G] :
    ({ obj _ := Opposite.op (SingleObj.star G)
       map g := (show SingleObj.star G ⟶ SingleObj.star G from MulOpposite.unop g).op
       map_id _ := rfl
       map_comp _ _ := rfl } : SingleObj Gᵐᵒᵖ ⥤ (SingleObj G)ᵒᵖ).IsIso :=
  IsoCat.isIso_functor
    { functor := _
      inverse :=
        { obj _ := SingleObj.star Gᵐᵒᵖ
          map g := (show Gᵐᵒᵖ from MulOpposite.op (show G from g.unop))
          map_id _ := rfl
          map_comp _ _ := rfl }
      unit_eq := rfl
      counit_eq := rfl }

/-- `ALGD-C0-INTRO-32` (例 32, p.14).
A functor `F : C → D` induces `F^op : C^op → D^op` with `F^op(a^op) = F(a)^op` and
`F^op(f^op) = F(f)^op`. -/
theorem functor_op {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D] (F : C ⥤ D) :
    (∀ a : C, F.op.obj (Opposite.op a) = Opposite.op (F.obj a)) ∧
      ∀ {a b : C} (f : a ⟶ b), F.op.map f.op = (F.map f).op :=
  ⟨fun _ ↦ rfl, fun _ ↦ rfl⟩

/-- The alternative opposite category of the remark on p.14: the same objects, `Hom(a, b)` the
morphisms `b → a` of `C`, and `g ∘^op f := f ∘ g`. -/
def OpAlt (C : Type u) : Type u := C

instance (C : Type u) [Category.{v} C] : Category.{v} (OpAlt C) where
  Hom a b := (show C from b) ⟶ (show C from a)
  id a := 𝟙 (show C from a)
  comp f g := g ≫ f
  id_comp _ := Category.comp_id _
  comp_id _ := Category.id_comp _
  assoc _ _ _ := (Category.assoc _ _ _).symm

/-- `ALGD-C0-INTRO-R04` (remark, pp.14–15).
With the alternative definition (same objects and morphisms, reversed `dom`, `cod` and
composition) `C^op` is a category and `(C^op)^op = C` holds strictly: the category structures
agree by `rfl`. With the first definition (mathlib's `Cᵒᵖ`), `(C^op)^op` is only isomorphic to
`C`. -/
theorem opposite_twice (C : Type u) [Category.{v} C] :
    (inferInstance : Category.{v} (OpAlt (OpAlt C))) = (inferInstance : Category.{v} C) ∧
      (unopUnop C).IsIso :=
  ⟨rfl, IsoCat.isIso_functor
    { functor := unopUnop C
      inverse := opOp C
      unit_eq := rfl
      counit_eq := rfl }⟩

/-! ## Axiom audit

Each verified declaration must depend only on Lean's standard axioms. The expected
output is pinned with `#guard_msgs`, so `lake build` fails if it changes. -/

/-- info: 'ProjectEpisteme.AlgD.Intro.category_axioms' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms category_axioms

/-- info: 'ProjectEpisteme.AlgD.Intro.set_category' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms set_category

/-- info: 'ProjectEpisteme.AlgD.Intro.grp_category' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms grp_category

/-- info: 'ProjectEpisteme.AlgD.Intro.top_category' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms top_category

/-- info: 'ProjectEpisteme.AlgD.Intro.functor_axioms' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms functor_axioms

/-- info: 'ProjectEpisteme.AlgD.Intro.forget_grp' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms forget_grp

/-- info: 'ProjectEpisteme.AlgD.Intro.isIso_iff' depends on axioms: [propext, Classical.choice] -/
#guard_msgs (whitespace := lax) in #print axioms isIso_iff

/-- info: 'ProjectEpisteme.AlgD.Intro.inverse_unique' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms inverse_unique

/-- info: 'ProjectEpisteme.AlgD.Intro.inv_spec' depends on axioms: [Classical.choice] -/
#guard_msgs (whitespace := lax) in #print axioms inv_spec

/-- info: 'ProjectEpisteme.AlgD.Intro.set_isIso_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms set_isIso_iff

/-- info: 'ProjectEpisteme.AlgD.Intro.grp_isIso_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms grp_isIso_iff

/-- info: 'ProjectEpisteme.AlgD.Intro.top_isIso_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms top_isIso_iff

/-- info: 'ProjectEpisteme.AlgD.Intro.functor_map_isIso' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms functor_map_isIso

/-- info: 'ProjectEpisteme.AlgD.Intro.forget_grp_iso' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms forget_grp_iso

/-- info: 'ProjectEpisteme.AlgD.Intro.empty_category' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms empty_category

/-- info: 'ProjectEpisteme.AlgD.Intro.punit_category' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms punit_category

/-- info: 'ProjectEpisteme.AlgD.Intro.two_category' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms two_category

/-- info: 'ProjectEpisteme.AlgD.Intro.three_category' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms three_category

/-- info: 'ProjectEpisteme.AlgD.Intro.parallelPair_cospan' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms parallelPair_cospan

/-- info: 'ProjectEpisteme.AlgD.Intro.discrete_category' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms discrete_category

/-- info: 'ProjectEpisteme.AlgD.Intro.preorder_category' depends on axioms: [Classical.choice] -/
#guard_msgs (whitespace := lax) in #print axioms preorder_category

/-- info: 'ProjectEpisteme.AlgD.Intro.cat_category' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms cat_category

/-- info: 'ProjectEpisteme.AlgD.Intro.cat_iso_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms cat_iso_iff

/-- info: 'ProjectEpisteme.AlgD.Intro.fin_categories' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms fin_categories

/-- info: 'ProjectEpisteme.AlgD.Intro.monoid_category' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms monoid_category

/-- info: 'ProjectEpisteme.AlgD.Intro.monoid_isIso_iff' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms monoid_isIso_iff

/-- info: 'ProjectEpisteme.AlgD.Intro.locallySmall_iff' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms locallySmall_iff

/-- info: 'ProjectEpisteme.AlgD.Intro.pi1_functor' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms pi1_functor

/-- info: 'ProjectEpisteme.AlgD.Intro.powersetFunctor' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms powersetFunctor

/-- info: 'ProjectEpisteme.AlgD.Intro.discreteFunctorEquiv' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms discreteFunctorEquiv

/-- info: 'ProjectEpisteme.AlgD.Intro.poset_functors' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms poset_functors

/-- info: 'ProjectEpisteme.AlgD.Intro.monoid_functors' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms monoid_functors

/-- info: 'ProjectEpisteme.AlgD.Intro.functor_leftAction' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms functor_leftAction

/-- info: 'ProjectEpisteme.AlgD.Intro.functor_rightAction' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms functor_rightAction

/-- info: 'ProjectEpisteme.AlgD.Intro.ContravariantFunctor' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms ContravariantFunctor

/-- info: 'ProjectEpisteme.AlgD.Intro.continuousFunctions' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms continuousFunctions

/-- info: 'ProjectEpisteme.AlgD.Intro.preimageFunctor' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms preimageFunctor

/-- info: 'ProjectEpisteme.AlgD.Intro.opposite_category' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms opposite_category

/-- info: 'ProjectEpisteme.AlgD.Intro.contravariantEquiv' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms contravariantEquiv

/-- info: 'ProjectEpisteme.AlgD.Intro.orderDual_isIso' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms orderDual_isIso

/-- info: 'ProjectEpisteme.AlgD.Intro.natOpFunctorEquiv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms natOpFunctorEquiv

/-- info: 'ProjectEpisteme.AlgD.Intro.singleObj_op_isIso' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms singleObj_op_isIso

/-- info: 'ProjectEpisteme.AlgD.Intro.functor_op' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms functor_op

/-- info: 'ProjectEpisteme.AlgD.Intro.opposite_twice' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms opposite_twice

/-- info: 'ProjectEpisteme.AlgD.Intro.pi1Functor' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms pi1Functor

end ProjectEpisteme.AlgD.Intro
