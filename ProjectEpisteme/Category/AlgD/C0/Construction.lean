/-
Copyright (c) 2026 Masahiko G. Yamada. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Algebra.Category.CommAlgCat.Basic
public import Mathlib.Algebra.Category.Grp.Basic
public import Mathlib.CategoryTheory.Discrete.SumsProducts
public import Mathlib.CategoryTheory.Limits.Types.Coproducts
public import Mathlib.CategoryTheory.Limits.Types.Products
public import Mathlib.CategoryTheory.SingleObj
public import Mathlib.CategoryTheory.Sums.Basic
public import ProjectEpisteme.Category.Basic.PointedTop
public import ProjectEpisteme.Category.Basic.Subcategory

/-!
# alg-d, Chapter 0: 圏の構成例 (Constructions of categories)

Source: alg-d, 「全ての概念はKan拡張である」, Chapter 0, `construction.pdf`
(<https://alg-d.com/math/kan_extension/construction.pdf>), printed date 2026-07-01,
SHA-256 `768f1096fdc77529a64edbdc907489711b8fc8fd531a2fc9d0985c02282844a7`,
retrieved 2026-11-26. Ledger: `docs/ledger/algd/C0-CONSTR.md`.

## Conventions

* The source's `C × D`, `C ⨿ D`, `C/x` and `x/C` are mathlib's `C × D`, `C ⊕ D`, `Over x`
  and `Under x`. The source composes as `g ∘ f`, mathlib as `f ≫ g`.
* `Set` is `Type u`, `1` is `PUnit` and `∅` is `PEmpty`. Sets, monoids and groups are regarded
  as categories through `Discrete` and `SingleObj`; the category `2 = {0 → 1}` is `Fin 2` with
  its order, as in 「圏論とは何か」 例 19.
* The source's identifications and isomorphisms of categories are stated as isomorphisms of
  categories: `Functor.IsIso` (full, faithful and bijective on objects) for a named functor.
* mathlib has no general notion of subcategory, only full and wide subcategories. A subcategory
  of `D` is given by a property `P` of objects and a multiplicative property `W` of
  morphisms of `D`: the library-layer `CategoryTheory.Subcategory P W` has the objects satisfying `P` and the morphisms of `D`
  satisfying `W` between them, with the composition and identities of `D`. Its inclusion
  `Subcategory.ι` is injective on objects and faithful. A functor exhibits a subcategory when
  it is injective on objects and faithful (`IsInclusion`); this is the source's
  `Ob(C) ⊂ Ob(D)`, `Mor(C) ⊂ Mor(D)`.
-/

@[expose] public section

namespace ProjectEpisteme.AlgD.Construction

open CategoryTheory Limits CategoryTheory.Prod

universe w v₁ v₂ u u₁ u₂

section Product

variable (C : Type u₁) [Category.{v₁} C] (D : Type u₂) [Category.{v₂} D]

/-- `ALGD-C0-CONSTR-D01` (定義 (直積), p.1).
The product category `C × D` has the pairs `⟨c, d⟩` as objects. A morphism
`⟨c, d⟩ → ⟨c', d'⟩` is a pair `⟨f : c → c', g : d → d'⟩`, composition is componentwise,
`⟨g, g'⟩ ∘ ⟨f, f'⟩ = ⟨g ∘ f, g' ∘ f'⟩`, and `id_⟨c, d⟩ = ⟨id_c, id_d⟩`. -/
theorem product_category :
    (∀ X Y : C × D, (X ⟶ Y) = ((X.1 ⟶ Y.1) × (X.2 ⟶ Y.2))) ∧
      (∀ {X Y Z : C × D} (f : X ⟶ Y) (g : Y ⟶ Z),
        f ≫ g = ((f.1 ≫ g.1, f.2 ≫ g.2) : (X.1 ⟶ Z.1) × (X.2 ⟶ Z.2))) ∧
      ∀ X : C × D, 𝟙 X = ((𝟙 X.1, 𝟙 X.2) : (X.1 ⟶ X.1) × (X.2 ⟶ X.2)) :=
  ⟨fun _ _ ↦ rfl, fun _ _ ↦ rfl, fun _ ↦ rfl⟩

/-- `ALGD-C0-CONSTR-D02` (prose, p.2).
The projection `P : C × D → C` sends `⟨c, d⟩` to `c` and `⟨f, g⟩` to `f`; the projection to `D`
is defined likewise. -/
theorem projections :
    (∀ X : C × D, (CategoryTheory.Prod.fst C D).obj X = X.1 ∧
        (CategoryTheory.Prod.snd C D).obj X = X.2) ∧
      ∀ {X Y : C × D} (f : X ⟶ Y),
        (CategoryTheory.Prod.fst C D).map f = f.1 ∧ (CategoryTheory.Prod.snd C D).map f = f.2 :=
  ⟨fun _ ↦ ⟨rfl, rfl⟩, fun _ ↦ ⟨rfl, rfl⟩⟩

end Product

/-- An equivalence whose functor and inverse are mutually inverse on objects is an isomorphism of
categories. -/
lemma isIso_functor_of_equivalence {C : Type u₁} [Category.{v₁} C] {D : Type u₂}
    [Category.{v₂} D] (e : C ≌ D) (h : ∀ X, e.inverse.obj (e.functor.obj X) = X)
    (h' : ∀ Y, e.functor.obj (e.inverse.obj Y) = Y) : e.functor.IsIso where
  faithful := e.faithful_functor
  full := e.full_functor
  bijective_obj := Function.bijective_iff_has_inverse.mpr ⟨e.inverse.obj, h, h'⟩

/-- `ALGD-C0-CONSTR-01` (例 1, p.1).
For sets `X`, `Y` regarded as discrete categories, the product category `X × Y` has only
identity morphisms, and it is the discrete category on the product set `X × Y`: the comparison
functor `Discrete (X × Y) → Discrete X × Discrete Y`, `⟨x, y⟩ ↦ ⟨x, y⟩`, is an isomorphism of
categories. -/
theorem discrete_prod (X : Type u₁) (Y : Type u₂) :
    (∀ {a b : Discrete X × Discrete Y} (f : a ⟶ b), ∃ h : a = b, f = eqToHom h) ∧
      (Discrete.productEquiv (J := X) (K := Y)).functor.IsIso := by
  refine ⟨fun {a b} f ↦ ?_, ?_⟩
  · have h : a = b := Prod.ext (Discrete.ext (Discrete.eq_of_hom f.1))
      (Discrete.ext (Discrete.eq_of_hom f.2))
    exact ⟨h, Subsingleton.elim _ _⟩
  · exact isIso_functor_of_equivalence _ (fun _ ↦ rfl) (fun _ ↦ rfl)

section SingleObj

variable (M : Type u₁) [Monoid M] (N : Type u₂) [Monoid N]

/-- The comparison functor from the product monoid `M × N`, regarded as a category, to the
product category `M × N`. It sends `⟨m, n⟩` to `⟨m, n⟩`. -/
def singleObjProd : SingleObj (M × N) ⥤ SingleObj M × SingleObj N where
  obj _ := (SingleObj.star M, SingleObj.star N)
  map f := (f.1, f.2)
  map_id _ := rfl
  map_comp _ _ := rfl

/-- `ALGD-C0-CONSTR-02` (例 2, p.1–2).
For monoids `M`, `N` regarded as categories, the product category `M × N` has a single object
`⟨∗, ∗⟩`, so it is a monoid, and it is the product monoid `M × N` regarded as a category: the
functor `singleObjProd`, which is the identity `⟨m, n⟩ ↦ ⟨m, n⟩` on morphisms, is an isomorphism of
categories. For groups `G`, `H` this is the statement for their underlying monoids, so the
product of groups as categories is the direct product group. -/
theorem singleObj_prod :
    (∀ a b : SingleObj M × SingleObj N, a = b) ∧
      (∀ f : SingleObj.star (M × N) ⟶ SingleObj.star (M × N),
        (singleObjProd M N).map f = ((f.1, f.2) : (SingleObj.star M ⟶ SingleObj.star M) ×
          (SingleObj.star N ⟶ SingleObj.star N))) ∧
      (singleObjProd M N).IsIso := by
  refine ⟨fun _ _ ↦ Subsingleton.elim _ _, fun _ ↦ rfl, ?_⟩
  exact (IsoCat.isIso_functor
    { functor := singleObjProd M N
      inverse :=
        { obj _ := SingleObj.star (M × N)
          map f := ((f.1, f.2) : M × N)
          map_id _ := rfl
          map_comp _ _ := rfl }
      unit_eq := rfl
      counit_eq := rfl })

end SingleObj

/-- The morphism `f : 0 → 1` of `2 = {0 → 1}`. -/
abbrev arrow01 : (0 : Fin 2) ⟶ 1 :=
  homOfLE (by decide)

/-- The morphisms of `2 × 2` correspond to the pairs of objects related componentwise by `≤`. -/
def homsEquiv :
    (Σ X Y : Fin 2 × Fin 2, X ⟶ Y) ≃ {p : (Fin 2 × Fin 2) × (Fin 2 × Fin 2) //
      p.1.1 ≤ p.2.1 ∧ p.1.2 ≤ p.2.2} where
  toFun f := ⟨(f.1, f.2.1), leOfHom f.2.2.1, leOfHom f.2.2.2⟩
  invFun p := ⟨p.1.1, p.1.2, (homOfLE p.2.1, homOfLE p.2.2)⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- `ALGD-C0-CONSTR-03` (例 3, p.2).
The product category `2 × 2` has the four objects `⟨0, 0⟩, ⟨0, 1⟩, ⟨1, 0⟩, ⟨1, 1⟩` and
`3 · 3 = 9` morphisms. The square with sides `⟨id₀, f⟩`, `⟨f, id₁⟩`, `⟨f, id₀⟩`, `⟨id₁, f⟩`
and diagonal `⟨f, f⟩` commutes: `⟨f, id₁⟩ ∘ ⟨id₀, f⟩ = ⟨f, f⟩ = ⟨id₁, f⟩ ∘ ⟨f, id₀⟩`.

The category structure on `Fin 2 × Fin 2` is the product category `CategoryTheory.prod'`, not
the category of the product order; `prod'_eq` below checks this. -/
theorem two_prod_two :
    Nat.card (Fin 2 × Fin 2) = 4 ∧ Nat.card (Σ X Y : Fin 2 × Fin 2, X ⟶ Y) = 9 ∧
      (𝟙 0 ×ₘ arrow01) ≫ (arrow01 ×ₘ 𝟙 1) = arrow01 ×ₘ arrow01 ∧
      (arrow01 ×ₘ 𝟙 0) ≫ (𝟙 1 ×ₘ arrow01) = arrow01 ×ₘ arrow01 := by
  refine ⟨by simp, ?_, rfl, rfl⟩
  rw [Nat.card_congr homsEquiv, Nat.card_eq_fintype_card]
  rfl

/-- The category instance found on `Fin 2 × Fin 2` is the product category. -/
theorem prod'_eq :
    (inferInstance : Category (Fin 2 × Fin 2)) = CategoryTheory.prod' (Fin 2) (Fin 2) :=
  rfl

section Sum

variable (C : Type u₁) [Category.{v₁} C] (D : Type u₂) [Category.{v₂} D]

/-- `ALGD-C0-CONSTR-D03` (定義 (直和), p.2–3).
In the coproduct `C ⨿ D`, every object is `inl a` with `a ∈ C` or `inr b` with `b ∈ D`.
`Hom(a, b)` is `Hom_C(a, b)` for `a, b ∈ C` and `Hom_D(a, b)` for `a, b ∈ D`: the inclusions are
bijective on hom-sets. There are no morphisms between an object of `C` and an object of `D`, and
composition and identities are those of `C` and `D`. -/
theorem sum_category :
    (∀ X : C ⊕ D, (∃ a, X = Sum.inl a) ∨ ∃ b, X = Sum.inr b) ∧
      (∀ a b : C, Function.Bijective ((Sum.inl_ C D).map : (a ⟶ b) → _)) ∧
      (∀ a b : D, Function.Bijective ((Sum.inr_ C D).map : (a ⟶ b) → _)) ∧
      (∀ (a : C) (b : D), IsEmpty ((Sum.inl a : C ⊕ D) ⟶ Sum.inr b)) ∧
      (∀ (a : D) (b : C), IsEmpty ((Sum.inr a : C ⊕ D) ⟶ Sum.inl b)) ∧
      (∀ {a b c : C} (f : a ⟶ b) (g : b ⟶ c),
        (Sum.inl_ C D).map (f ≫ g) = (Sum.inl_ C D).map f ≫ (Sum.inl_ C D).map g) ∧
      (∀ {a b c : D} (f : a ⟶ b) (g : b ⟶ c),
        (Sum.inr_ C D).map (f ≫ g) = (Sum.inr_ C D).map f ≫ (Sum.inr_ C D).map g) ∧
      (∀ a : C, (Sum.inl_ C D).map (𝟙 a) = 𝟙 _) ∧ ∀ b : D, (Sum.inr_ C D).map (𝟙 b) = 𝟙 _ := by
  refine ⟨fun X ↦ ?_, fun a b ↦ ⟨fun f g h ↦ ?_, fun g ↦ ⟨g.down, rfl⟩⟩,
    fun a b ↦ ⟨fun f g h ↦ ?_, fun g ↦ ⟨g.down, rfl⟩⟩, fun _ _ ↦ ⟨fun f ↦ ?_⟩,
    fun _ _ ↦ ⟨fun f ↦ ?_⟩, fun _ _ ↦ rfl, fun _ _ ↦ rfl, fun _ ↦ rfl, fun _ ↦ rfl⟩
  · rcases X with a | b
    · exact Or.inl ⟨a, rfl⟩
    · exact Or.inr ⟨b, rfl⟩
  · exact congrArg ULift.down h
  · exact congrArg ULift.down h
  · exact (CategoryTheory.hom_inl_inr_false _ _ f).elim
  · exact (CategoryTheory.hom_inr_inl_false _ _ f).elim

end Sum

/-- `ALGD-C0-CONSTR-04` (例 4, p.3).
For sets `X`, `Y` regarded as discrete categories, `X ⨿ Y` is the disjoint union `X ⊔ Y` regarded
as a discrete category: the comparison functor `Discrete (X ⊕ Y) → Discrete X ⊕ Discrete Y` is an
isomorphism of categories. -/
theorem discrete_sum (X : Type u₁) (Y : Type u₂) :
    (Discrete.sumEquiv (J := X) (K := Y)).functor.IsIso :=
  isIso_functor_of_equivalence _ (fun ⟨x⟩ ↦ by cases x <;> rfl) (fun y ↦ by cases y <;> rfl)

section Slice

variable {C : Type u₁} [Category.{v₁} C]

/-- `ALGD-C0-CONSTR-D04` (定義 (スライス圏), p.3).
In the slice category `C/x` an object is a morphism `f : a → x` of `C`. A morphism from
`f : a → x` to `g : b → x` is exactly a morphism `h : a → b` with `g ∘ h = f`, and composition
and identities are those of `C`. -/
theorem slice_category (x : C) :
    (∀ {a : C} (f : a ⟶ x), (Over.mk f).left = a ∧ (Over.mk f).hom = f) ∧
      (∀ f : Over x, Over.mk f.hom = f) ∧
      (∀ {f g : Over x} (h : f ⟶ g), h.left ≫ g.hom = f.hom) ∧
      (∀ (f g : Over x) (h : f.left ⟶ g.left), h ≫ g.hom = f.hom → ∃ k : f ⟶ g, k.left = h) ∧
      (∀ {f g k : Over x} (h : f ⟶ g) (h' : g ⟶ k), (h ≫ h').left = h.left ≫ h'.left) ∧
      ∀ f : Over x, (𝟙 f : f ⟶ f).left = 𝟙 f.left :=
  ⟨fun _ ↦ ⟨rfl, rfl⟩, fun _ ↦ rfl, fun h ↦ Over.w h, fun _ _ h w ↦ ⟨Over.homMk h w, rfl⟩,
    fun _ _ ↦ rfl, fun _ ↦ rfl⟩

/-- `ALGD-C0-CONSTR-D05` (定義 (コスライス圏), p.3).
In the coslice category `x/C` an object is a morphism `f : x → a` of `C`. A morphism from
`f : x → a` to `g : x → b` is exactly a morphism `h : a → b` with `h ∘ f = g`, and composition
and identities are those of `C`. -/
theorem coslice_category (x : C) :
    (∀ {a : C} (f : x ⟶ a), (Under.mk f).right = a ∧ (Under.mk f).hom = f) ∧
      (∀ f : Under x, Under.mk f.hom = f) ∧
      (∀ {f g : Under x} (h : f ⟶ g), f.hom ≫ h.right = g.hom) ∧
      (∀ (f g : Under x) (h : f.right ⟶ g.right), f.hom ≫ h = g.hom →
        ∃ k : f ⟶ g, k.right = h) ∧
      (∀ {f g k : Under x} (h : f ⟶ g) (h' : g ⟶ k), (h ≫ h').right = h.right ≫ h'.right) ∧
      ∀ f : Under x, (𝟙 f : f ⟶ f).right = 𝟙 f.right :=
  ⟨fun _ ↦ ⟨rfl, rfl⟩, fun _ ↦ rfl, fun h ↦ Under.w h, fun _ _ h w ↦ ⟨Under.homMk h w, rfl⟩,
    fun _ _ ↦ rfl, fun _ ↦ rfl⟩

end Slice

/-- `ALGD-C0-CONSTR-05` (例 5, p.3–4).
For a one-element set `1`, the functor `F : Set/1 → Set` with `F(f) = dom(f)` and `F(h) = h` is
an isomorphism of categories `Set/1 ≅ Set` (the boxed remark). Likewise `∅/Set ≅ Set`, through
the codomain functor. -/
theorem over_punit_isIso :
    (∀ f : Over (PUnit.{u + 1} : Type u), (Over.forget _).obj f = f.left) ∧
      (∀ {f g : Over (PUnit.{u + 1} : Type u)} (h : f ⟶ g), (Over.forget _).map h = h.left) ∧
      (Over.forget (PUnit.{u + 1} : Type u)).IsIso ∧ (Under.forget (PEmpty.{u + 1} : Type u)).IsIso := by
  refine ⟨fun _ ↦ rfl, fun _ ↦ rfl, ?_, ?_⟩
  · exact isIso_functor_of_equivalence (Over.equivalenceOfIsTerminal Types.isTerminalPUnit.{u})
      (fun X ↦ ((CostructuredArrow.eq_mk X).trans
        (congrArg Over.mk (Types.isTerminalPUnit.hom_ext _ _))).symm) (fun _ ↦ rfl)
  · exact isIso_functor_of_equivalence (Under.equivalenceOfIsInitial Types.isInitialPEmpty.{u})
      (fun X ↦ ((StructuredArrow.eq_mk X).trans
        (congrArg Under.mk (Types.isInitialPEmpty.hom_ext _ _))).symm) (fun _ ↦ rfl)

/-- `ALGD-C0-CONSTR-06` (例 6, p.4).
For a commutative ring `k`, the coslice category `k/CRing` is the category of (commutative)
`k`-algebras: the functor `CommAlgCat k → k/CRing`, which sends an algebra `A` to its structure
map `k → A`, is an isomorphism of categories. -/
theorem commAlgCat_isIso_under (k : CommRingCat.{u}) :
    (commAlgCatEquivUnder k).functor.IsIso := by
  refine isIso_functor_of_equivalence _ ?_ (fun _ ↦ rfl)
  rintro ⟨A, _, _⟩
  dsimp [commAlgCatEquivUnder, CommRingCat.mkUnder]
  congr 1
  exact Algebra.algebra_ext _ _ fun _ ↦ rfl

/-- `ALGD-C0-CONSTR-07` (例 7, p.4).
For the one-point space `1`, `1/Top ≅ Top∗`: the functor sending `x : 1 → X` to the pointed space
`⟨X, x(∗)⟩` is an isomorphism of categories. `Top∗` is the category of pointed spaces of
「圏論とは何か」 例 10 (`PointedTopCat`). -/
theorem under_punit_isIso_pointedTopCat :
    (∀ X : Under (TopCat.of PUnit.{u + 1}),
        (PointedTopCat.fromUnder.obj X).carrier = X.right ∧
          (PointedTopCat.fromUnder.obj X).point = X.hom PUnit.unit) ∧
      (PointedTopCat.fromUnder.{u}).IsIso :=
  ⟨fun _ ↦ ⟨rfl, rfl⟩, inferInstance⟩

section Subcategory

variable {D : Type u₂} [Category.{v₂} D]

/-- A functor exhibits its source as a subcategory of its target when it is injective on objects
and faithful, that is, injective on all morphisms. -/
def IsInclusion {C : Type u₁} [Category.{v₁} C] (F : C ⥤ D) : Prop :=
  Function.Injective F.obj ∧ F.Faithful

/-- `ALGD-C0-CONSTR-D06` (定義 (部分圏), p.4).
A subcategory `C ⊂ D`, given by the objects `P` and the morphisms `W`: its objects are objects of
`D` (`ι` is injective on objects with image `P`), its morphisms `a → b` are morphisms of `D`
(`ι` is faithful) satisfying `W`, and every such morphism of `D` belongs to it. The domain,
codomain, composition and identities are those of `D`. -/
theorem subcategory (P : ObjectProperty D) (W : MorphismProperty D) [W.IsMultiplicative] :
    IsInclusion (Subcategory.ι P W) ∧ Set.range (Subcategory.ι P W).obj = {x | P x} ∧
      (∀ {a b : Subcategory P W} (f : a ⟶ b), W ((Subcategory.ι P W).map f)) ∧
      (∀ (a b : Subcategory P W) (g : (Subcategory.ι P W).obj a ⟶ (Subcategory.ι P W).obj b),
        W g → ∃ f : a ⟶ b, (Subcategory.ι P W).map f = g) ∧
      (∀ {a b c : Subcategory P W} (f : a ⟶ b) (g : b ⟶ c),
        (Subcategory.ι P W).map (f ≫ g) = (Subcategory.ι P W).map f ≫ (Subcategory.ι P W).map g) ∧
      ∀ a : Subcategory P W, (Subcategory.ι P W).map (𝟙 a) = 𝟙 _ :=
  ⟨⟨Subcategory.ι_obj_injective P W, inferInstance⟩, Subcategory.range_ι_obj P W,
    Subcategory.ι_map_mem P W, Subcategory.exists_ι_map_eq P W, fun _ _ ↦ rfl, fun _ ↦ rfl⟩

/-- `ALGD-C0-CONSTR-D07` (定義 (充満部分圏), p.4).
A subcategory is full, `Hom_C(a, b) = Hom_D(a, b)` for all `a, b ∈ C`, exactly when its inclusion
is a full functor, that is, when `W` contains every morphism of `D` between objects satisfying
`P`. mathlib's full subcategory `ObjectProperty.FullSubcategory` is the case `W = ⊤`. -/
theorem full_subcategory_iff (P : ObjectProperty D) (W : MorphismProperty D) [W.IsMultiplicative] :
    (Subcategory.ι P W).Full ↔ ∀ (a b : D), P a → P b → ∀ g : a ⟶ b, W g :=
  Subcategory.full_ι_iff P W

lemma isInclusion_incl {P P' : ObjectProperty D} {W W' : MorphismProperty D}
    [W.IsMultiplicative] [W'.IsMultiplicative] (hP : P ≤ P') (hW : W ≤ W') :
    IsInclusion (Subcategory.incl hP hW) :=
  ⟨Subcategory.incl_obj_injective hP hW, inferInstance⟩

/-- `ALGD-C0-CONSTR-12` (例 12, p.5).
For a collection `X ⊂ Ob(C)`, the subcategory with objects `X` and `Hom_D(a, b) = Hom_C(a, b)` for
`a, b ∈ X` is a full subcategory. It is mathlib's `ObjectProperty.FullSubcategory X`, whose
inclusion is full and faithful. -/
theorem full_subcategory_of_objects (X : ObjectProperty D) :
    (Subcategory.ι X ⊤).Full ∧ IsInclusion X.ι ∧ X.ι.Full :=
  ⟨(full_subcategory_iff X ⊤).2 fun _ _ _ _ _ ↦ trivial,
    ⟨fun _ _ h ↦ ObjectProperty.FullSubcategory.ext h, inferInstance⟩, inferInstance⟩

end Subcategory

section Sets

/-- The injective maps, as a property of morphisms of `Set`. -/
def injective : MorphismProperty (Type u) :=
  fun _ _ f ↦ Function.Injective f

instance : (injective.{u}).IsMultiplicative where
  id_mem _ := Function.injective_id
  comp_mem _ _ hf hg := hg.comp hf

/-- `Inj`: sets and injective maps. -/
abbrev Inj := Subcategory (⊤ : ObjectProperty (Type u)) injective.{u}

/-- `FinSet`: finite sets and maps. -/
abbrev FinSet := Subcategory (fun X : Type u ↦ Finite X) ⊤

/-- `FinInj`: finite sets and injective maps. -/
abbrev FinInj := Subcategory (fun X : Type u ↦ Finite X) injective.{u}

/-- `ALGD-C0-CONSTR-08` (例 8, p.4–5).
`Inj`, `FinSet` and `FinInj` are categories, with composition of maps as composition.
`FinInj ⊂ Inj ⊂ Set` and `FinInj ⊂ FinSet ⊂ Set` are subcategories: each inclusion is injective
on objects and faithful, and the inclusions commute. `FinInj ⊂ Inj` and `FinSet ⊂ Set` are full
subcategories. -/
theorem inj_finSet_finInj :
    IsInclusion (Subcategory.incl.{u} (fun _ _ ↦ trivial) le_rfl :
        FinInj.{u} ⥤ Inj.{u}) ∧
      IsInclusion (Subcategory.ι _ _ : Inj.{u} ⥤ Type u) ∧
      IsInclusion (Subcategory.incl.{u} le_rfl le_top : FinInj.{u} ⥤ FinSet.{u}) ∧
      IsInclusion (Subcategory.ι _ _ : FinSet.{u} ⥤ Type u) ∧
      (Subcategory.incl.{u} (fun _ _ ↦ trivial) le_rfl ⋙ Subcategory.ι _ _ : FinInj.{u} ⥤ Type u) =
        Subcategory.ι _ _ ∧
      (Subcategory.incl.{u} le_rfl le_top ⋙ Subcategory.ι _ _ : FinInj.{u} ⥤ Type u) =
        Subcategory.ι _ _ ∧
      (Subcategory.incl.{u} (fun _ _ ↦ trivial) le_rfl : FinInj.{u} ⥤ Inj.{u}).Full ∧
      (Subcategory.ι _ _ : FinSet.{u} ⥤ Type u).Full :=
  ⟨isInclusion_incl _ _, (subcategory _ _).1, isInclusion_incl _ _, (subcategory _ _).1, rfl, rfl,
    ⟨fun {_ _} g ↦ ⟨⟨g.1, g.2⟩, rfl⟩⟩, (full_subcategory_iff _ _).2 fun _ _ _ _ _ ↦ trivial⟩

end Sets

/-- `ALGD-C0-CONSTR-09` (例 9, p.5).
`Ab ⊂ Grp` is a full subcategory: the functor regarding an abelian group as a group is injective
on objects, faithful and full. mathlib writes `Ab` multiplicatively here, as `CommGrpCat`. -/
theorem commGrp_full_subcategory :
    IsInclusion (forget₂ CommGrpCat.{u} GrpCat.{u}) ∧ (forget₂ CommGrpCat.{u} GrpCat.{u}).Full := by
  refine ⟨⟨?_, inferInstance⟩, inferInstance⟩
  intro X Y h
  obtain ⟨A⟩ := X
  obtain ⟨B⟩ := Y
  change GrpCat.of A = GrpCat.of B at h
  simp only [GrpCat.of, GrpCat.mk.injEq] at h
  obtain ⟨rfl, h⟩ := h
  rename_i iA iB
  have : iA = iB := CommGroup.toGroup_injective (eq_of_heq h)
  subst this
  rfl

/-- `ALGD-C0-CONSTR-10` (例 10, p.5).
For a set `X` regarded as a discrete category, a subcategory is a subset: every subcategory is
full, and its morphisms are determined by its objects, since the only morphisms are identities. -/
theorem discrete_subcategory (X : Type u) (P : ObjectProperty (Discrete X))
    (W : MorphismProperty (Discrete X)) [W.IsMultiplicative] :
    (Subcategory.ι P W).Full ∧ ∀ (W' : MorphismProperty (Discrete X)) [W'.IsMultiplicative]
      (a b : Discrete X), P a → P b → ∀ g : a ⟶ b, W g ↔ W' g := by
  have key : ∀ (W' : MorphismProperty (Discrete X)) [W'.IsMultiplicative] (a b : Discrete X)
      (g : a ⟶ b), W' g := by
    intro W' _ a b g
    obtain ⟨a⟩ := a
    obtain ⟨b⟩ := b
    obtain rfl : a = b := Discrete.eq_of_hom g
    rw [Subsingleton.elim g (𝟙 _)]
    exact W'.id_mem _
  exact ⟨(full_subcategory_iff P W).2 fun a b _ _ g ↦ key W a b g,
    fun W' _ a b _ _ g ↦ ⟨fun _ ↦ key W' a b g, fun _ ↦ key W a b g⟩⟩

section Group

variable {G : Type u} [Group G]

/-- The elements of a subgroup `H`, as a property of morphisms of `G` regarded as a category. -/
def subgroupHoms (H : Subgroup G) : MorphismProperty (SingleObj G) :=
  fun _ _ g ↦ (g : G) ∈ H

instance (H : Subgroup G) : (subgroupHoms H).IsMultiplicative where
  id_mem _ := H.one_mem
  comp_mem f g hf hg := by
    simp only [subgroupHoms, SingleObj.comp_as_mul] at hf hg ⊢
    exact H.mul_mem hg hf

/-- The integers `≥ 0` in `ℤ`, regarded as morphisms of the group `ℤ` as a category. -/
def nonnegHoms : MorphismProperty (SingleObj (Multiplicative ℤ)) :=
  fun _ _ g ↦ 0 ≤ Multiplicative.toAdd g

instance : nonnegHoms.IsMultiplicative where
  id_mem _ := le_refl (0 : ℤ)
  comp_mem f g hf hg := by
    simp only [nonnegHoms, SingleObj.comp_as_mul] at hf hg ⊢
    exact add_nonneg hg hf

/-- `ALGD-C0-CONSTR-11` (例 11, p.5).
For a group `G` and a proper subgroup `H ⊊ G`, regarded as categories, `H ⊂ G` is a subcategory
but not a full one. Conversely a subcategory `C ⊂ G` with `C ≠ 0` (it has an object) has exactly
one object, so it is a monoid, but it need not be a group: the morphisms `≥ 0` of `ℤ` form a
subcategory in which `1` has no inverse. -/
theorem subgroup_subcategory (H : Subgroup G) (hH : H ≠ ⊤) :
    IsInclusion (Subcategory.ι ⊤ (subgroupHoms H)) ∧ ¬ (Subcategory.ι ⊤ (subgroupHoms H)).Full ∧
      (∀ (P : ObjectProperty (SingleObj G)) (W : MorphismProperty (SingleObj G))
        [W.IsMultiplicative], Nonempty (Subcategory P W) → Subsingleton (Subcategory P W) ∧
          Nonempty (Subcategory P W)) ∧
      ∃ g : Subcategory.mk (P := ⊤) (W := nonnegHoms) (SingleObj.star _) trivial ⟶
        Subcategory.mk (SingleObj.star _) trivial, ¬ IsIso g := by
  refine ⟨(subcategory _ _).1, fun hfull ↦ hH ?_, fun P W _ h ↦ ⟨⟨fun a b ↦ ?_⟩, h⟩, ?_⟩
  · rw [full_subcategory_iff] at hfull
    exact eq_top_iff.2 fun g _ ↦ hfull (SingleObj.star G) (SingleObj.star G) trivial trivial g
  · exact ObjectProperty.FullSubcategory.ext (Subsingleton.elim _ _)
  · refine ⟨⟨Multiplicative.ofAdd 1, (zero_le_one : (0 : ℤ) ≤ 1)⟩, fun h ↦ ?_⟩
    obtain ⟨⟨i, hi⟩, hgi, _⟩ := h.out
    have h1 := congrArg (fun x ↦ Multiplicative.toAdd x.hom) hgi
    simp only [InducedWideCategory.category_comp_hom, InducedWideCategory.category_id_hom,
      SingleObj.comp_as_mul, SingleObj.id_as_one, toAdd_one] at h1
    change Multiplicative.toAdd i + 1 = 0 at h1
    simp only [nonnegHoms] at hi
    omega

end Group

/-! ## Axiom audit

Each verified declaration must depend only on Lean's standard axioms. The expected
output is pinned with `#guard_msgs`, so `lake build` fails if it changes. -/

/-- info: 'ProjectEpisteme.AlgD.Construction.product_category' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms product_category

/-- info: 'ProjectEpisteme.AlgD.Construction.projections' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms projections

/-- info: 'ProjectEpisteme.AlgD.Construction.discrete_prod' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms discrete_prod

/-- info: 'ProjectEpisteme.AlgD.Construction.singleObj_prod' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms singleObj_prod

/-- info: 'ProjectEpisteme.AlgD.Construction.two_prod_two' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms two_prod_two

/-- info: 'ProjectEpisteme.AlgD.Construction.sum_category' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms sum_category

/-- info: 'ProjectEpisteme.AlgD.Construction.discrete_sum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms discrete_sum

/-- info: 'ProjectEpisteme.AlgD.Construction.slice_category' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms slice_category

/-- info: 'ProjectEpisteme.AlgD.Construction.coslice_category' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms coslice_category

/-- info: 'ProjectEpisteme.AlgD.Construction.over_punit_isIso' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms over_punit_isIso

/-- info: 'ProjectEpisteme.AlgD.Construction.commAlgCat_isIso_under' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms commAlgCat_isIso_under

/-- info: 'ProjectEpisteme.AlgD.Construction.under_punit_isIso_pointedTopCat' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms under_punit_isIso_pointedTopCat

/-- info: 'ProjectEpisteme.AlgD.Construction.subcategory' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms subcategory

/-- info: 'ProjectEpisteme.AlgD.Construction.full_subcategory_iff' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms full_subcategory_iff

/-- info: 'ProjectEpisteme.AlgD.Construction.full_subcategory_of_objects' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms full_subcategory_of_objects

/-- info: 'ProjectEpisteme.AlgD.Construction.inj_finSet_finInj' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms inj_finSet_finInj

/-- info: 'ProjectEpisteme.AlgD.Construction.commGrp_full_subcategory' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms commGrp_full_subcategory

/-- info: 'ProjectEpisteme.AlgD.Construction.discrete_subcategory' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms discrete_subcategory

/-- info: 'ProjectEpisteme.AlgD.Construction.subgroup_subcategory' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms subgroup_subcategory

/-- info: 'ProjectEpisteme.AlgD.Construction.isIso_functor_of_equivalence' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms isIso_functor_of_equivalence

/-- info: 'ProjectEpisteme.AlgD.Construction.homsEquiv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms homsEquiv

/-- info: 'ProjectEpisteme.AlgD.Construction.prod'_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms prod'_eq

/-- info: 'ProjectEpisteme.AlgD.Construction.isInclusion_incl' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms isInclusion_incl

end ProjectEpisteme.AlgD.Construction
