/-
Copyright (c) 2026 Masahiko G. Yamada. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.CategoryTheory.Adjunction.Limits
public import Mathlib.CategoryTheory.Adjunction.Mates
public import Mathlib.CategoryTheory.Adjunction.Opposites
public import Mathlib.CategoryTheory.IsoCat
public import Mathlib.CategoryTheory.Limits.Opposites
public import Mathlib.CategoryTheory.Limits.Presheaf
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.BinaryProducts
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Terminal
public import Mathlib.CategoryTheory.Limits.Shapes.BinaryProducts.BinaryProducts
public import Mathlib.CategoryTheory.Limits.Shapes.Opposites.Products
public import Mathlib.CategoryTheory.Limits.Types.Coproducts
public import Mathlib.CategoryTheory.PEmpty
public import Mathlib.CategoryTheory.PUnit
public import Mathlib.CategoryTheory.Sums.Basic
public import Mathlib.SetTheory.Ordinal.Family

/-!
# alg-d, Chapter 2: 圏の「対数」 (The "logarithm" of a category)

Source: alg-d, 「全ての概念はKan拡張である」, Chapter 2, `log.pdf`
(<https://alg-d.com/math/kan_extension/log.pdf>), printed date 2026-08-08,
SHA-256 `f5b97ba38438507d607cfda5022d253ae12c366d6c53bd38a8b0caa4d3073ae7`,
retrieved 2026-11-30. Ledger: `docs/ledger/algd/C2-LOG.md`.

## Conventions

* `F ⊣ G : C → D` means `F : C ⥤ D` is left adjoint to `G : D ⥤ C`, with unit
  `η : 𝟭 C ⟶ F ⋙ G`. An object of `Adj C D` bundles `F`, `G` and the adjunction, and a morphism
  `(F ⊣ G) ⟶ (F' ⊣ G')` is a natural transformation `F ⟶ F'` (定義, p.2).
* `C * D := Adj(C, D^op)^op` is `Ast C D := (Adj C Dᵒᵖ)ᵒᵖ`, and `C^{log(D)}` is
  `LogPow C D := Ast C D`; `log(D)` on its own is not defined (footnote 2).
* An isomorphism of categories (`≅` in the source) is a functor with `Functor.IsIso` (full,
  faithful and bijective on objects). An equivalence (`≃`) is mathlib's `≌`.
* `𝟙` is `Discrete PUnit` and `𝟘` is `Discrete PEmpty`.
-/

@[expose] public section

noncomputable section

namespace ProjectEpisteme.AlgD.Log

open CategoryTheory Limits Functor Opposite

universe w v v₁ v₂ v₃ u u₁ u₂ u₃

/-! ## Commutativity and distributivity of `⨿` and `×` for categories (p.1) -/

section Distrib

variable (A : Type u₁) [Category.{v₁} A] (B : Type u₂) [Category.{v₂} B]
  (C : Type u₃) [Category.{v₃} C]

/-- `(A × C) ⨿ (B × C) → (A ⨿ B) × C`, the inverse of the distributive law. -/
def sumProdFunctor : (A × C) ⊕ (B × C) ⥤ (A ⊕ B) × C :=
  ((Sum.inl_ A B).prod (𝟭 C)).sum' ((Sum.inr_ A B).prod (𝟭 C))

instance sumProdFunctor_isIso : (sumProdFunctor A B C).IsIso where
  faithful := ⟨fun {X Y} f g h ↦ by
    have h₁ := congrArg (fun k ↦ Prod.fst k) h
    have h₂ := congrArg (fun k ↦ Prod.snd k) h
    rcases X with x | x <;> rcases Y with y | y
    · exact congrArg ULift.up (Prod.ext (congrArg ULift.down h₁) h₂)
    · exact (hom_inl_inr_false _ _ f).elim
    · exact (hom_inr_inl_false _ _ f).elim
    · exact congrArg ULift.up (Prod.ext (congrArg ULift.down h₁) h₂)⟩
  full := ⟨fun {X Y} g ↦ by
    rcases X with x | x <;> rcases Y with y | y
    · exact ⟨ULift.up (Prod.mkHom g.1.down g.2), rfl⟩
    · exact (hom_inl_inr_false _ _ g.1).elim
    · exact (hom_inr_inl_false _ _ g.1).elim
    · exact ⟨ULift.up (Prod.mkHom g.1.down g.2), rfl⟩⟩
  bijective_obj := by
    refine ⟨fun X Y h ↦ ?_, fun Z ↦ ?_⟩
    · rcases X with x | x <;> rcases Y with y | y <;>
        simp_all [sumProdFunctor, Prod.ext_iff]
    · obtain ⟨a | b, c⟩ := Z
      · exact ⟨Sum.inl (a, c), rfl⟩
      · exact ⟨Sum.inr (b, c), rfl⟩

/-- `ALGD-C2-LOG-R02` (prose, p.1).
Taking the direct sum `⨿` of categories as sum and the direct product `×` as product, both are
commutative, `A ⨿ B ≅ B ⨿ A` and `A × B ≅ B × A`, and the distributive law
`(A ⨿ B) × C ≅ (A × C) ⨿ (B × C)` holds, as isomorphisms of categories. The distributive law is
stated for the inverse functor `(A × C) ⨿ (B × C) → (A ⨿ B) × C`. -/
theorem sum_prod_distrib :
    (CategoryTheory.Sum.swap A B).IsIso ∧ (CategoryTheory.Prod.swap A B).IsIso ∧ (sumProdFunctor A B C).IsIso :=
  ⟨{ bijective_obj := Function.bijective_iff_has_inverse.mpr
        ⟨(CategoryTheory.Sum.swap B A).obj, fun X ↦ by cases X <;> rfl, fun X ↦ by cases X <;> rfl⟩ },
    { bijective_obj := Function.bijective_iff_has_inverse.mpr
        ⟨(CategoryTheory.Prod.swap B A).obj, fun _ ↦ rfl, fun _ ↦ rfl⟩ },
    inferInstance⟩

end Distrib

/-! ## 命題 1: transformations of left adjoints and of right adjoints -/

section Prop1

variable {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D]
variable {F F' : C ⥤ D} {G G' : D ⥤ C} (adj : F ⊣ G) (adj' : F' ⊣ G')

/-- `φ : F ⟶ F'` and `ψ : G' ⟶ G` satisfy the source's equation `(Gφ) ∘ η = (ψF') ∘ η'` if and only
if `ψ` is the conjugate of `φ`. -/
theorem unit_comp_eq_iff (φ : F ⟶ F') (ψ : G' ⟶ G) :
    adj.unit ≫ whiskerRight φ G = adj'.unit ≫ whiskerLeft F' ψ ↔
      conjugateEquiv adj' adj φ = ψ := by
  constructor
  · intro h
    ext d
    have h₁ := congr_app h (G'.obj d)
    have h₂ := unit_conjugateEquiv adj' adj φ (G'.obj d)
    dsimp at h₁ h₂
    have key : ∀ θ : G' ⟶ G, θ.app d =
        adj'.unit.app (G'.obj d) ≫ θ.app (F'.obj (G'.obj d)) ≫ G.map (adj'.counit.app d) := by
      intro θ
      rw [← θ.naturality, ← Category.assoc, adj'.right_triangle_components]
      simp
    rw [key, key ψ, ← Category.assoc, ← Category.assoc, h₂, ← h₁]
  · rintro rfl
    ext c
    exact (unit_conjugateEquiv adj' adj φ c).symm

/-- `ALGD-C2-LOG-01` (命題 1, p.1–2).
For adjunctions `F ⊣ G` and `F' ⊣ G' : C → D` with units `η` and `η'`, natural transformations
`φ : F ⇒ F'` and `ψ : G' ⇒ G` correspond one to one through the equation `(Gφ) ∘ η = (ψF') ∘ η'`:
for every `φ` there is a unique `ψ` satisfying it, and for every `ψ` a unique `φ`. -/
theorem natTrans_correspondence :
    (∀ φ : F ⟶ F', ∃! ψ : G' ⟶ G,
        adj.unit ≫ whiskerRight φ G = adj'.unit ≫ whiskerLeft F' ψ) ∧
    (∀ ψ : G' ⟶ G, ∃! φ : F ⟶ F',
        adj.unit ≫ whiskerRight φ G = adj'.unit ≫ whiskerLeft F' ψ) := by
  simp only [unit_comp_eq_iff]
  exact ⟨fun φ ↦ ⟨_, rfl, fun _ h ↦ h.symm⟩,
    fun ψ ↦ ⟨(conjugateEquiv adj' adj).symm ψ, by simp,
      fun _ h ↦ by rw [← h, Equiv.symm_apply_apply]⟩⟩

end Prop1

/-! ## 定義: the category `Adj(C, D)` -/

section AdjCat

variable (C : Type u₁) [Category.{v₁} C] (D : Type u₂) [Category.{v₂} D]

/-- `ALGD-C2-LOG-D01` (定義, p.2).
The category `Adj(C, D)` of adjunctions. Its objects are adjunctions `F ⊣ G : C → D`, and
`Hom((F ⊣ G), (F' ⊣ G')) := Hom_{D^C}(F, F') ≅ Hom_{C^D}(G', G)` (the second form is
`Adj.homEquiv`, by 命題 1). -/
structure Adj where
  /-- The left adjoint `F : C ⥤ D`. -/
  left : C ⥤ D
  /-- The right adjoint `G : D ⥤ C`. -/
  right : D ⥤ C
  /-- The adjunction `F ⊣ G`. -/
  adj : left ⊣ right

namespace Adj

variable {C D}

/-- A morphism `(F ⊣ G) ⟶ (F' ⊣ G')` in `Adj(C, D)`: a natural transformation `F ⟶ F'`. -/
@[ext]
structure Hom (X Y : Adj C D) where
  /-- The underlying transformation of left adjoints. -/
  hom : X.left ⟶ Y.left

/-- The category structure on `Adj(C, D)`, with morphisms the transformations of left adjoints. -/
@[simps id_hom comp_hom]
instance category : Category.{max u₁ v₂} (Adj C D) where
  Hom := Hom
  id X := ⟨𝟙 X.left⟩
  comp f g := ⟨f.hom ≫ g.hom⟩

@[ext]
lemma hom_ext {X Y : Adj C D} {f g : X ⟶ Y} (h : f.hom = g.hom) : f = g :=
  Hom.ext h

/-- Construct a morphism of `Adj(C, D)` from a transformation of left adjoints. -/
@[simps]
def homMk {X Y : Adj C D} (f : X.left ⟶ Y.left) : X ⟶ Y := ⟨f⟩

/-- Construct an isomorphism of `Adj(C, D)` from an isomorphism of left adjoints. -/
@[simps]
def isoMk {X Y : Adj C D} (e : X.left ≅ Y.left) : X ≅ Y where
  hom := homMk e.hom
  inv := homMk e.inv

/-- `Hom_{Adj(C, D)}((F ⊣ G), (F' ⊣ G')) ≅ Hom_{C^D}(G', G)`, by conjugation (命題 1). -/
def homEquiv (X Y : Adj C D) : (X ⟶ Y) ≃ (Y.right ⟶ X.right) :=
  (Equiv.mk Hom.hom Hom.mk (fun _ ↦ rfl) (fun _ ↦ rfl)).trans (conjugateEquiv Y.adj X.adj)

@[simp]
lemma homEquiv_id (X : Adj C D) : homEquiv X X (𝟙 X) = 𝟙 _ := by
  simp [homEquiv]

@[simp]
lemma homEquiv_comp {X Y Z : Adj C D} (f : X ⟶ Y) (g : Y ⟶ Z) :
    homEquiv X Z (f ≫ g) = homEquiv Y Z g ≫ homEquiv X Y f := by
  simp [homEquiv, conjugateEquiv_comp]

end Adj

/-- `ALGD-C2-LOG-D02` (定義, p.2).
`C * D := Adj(C, D^op)^op`. -/
abbrev Ast : Type _ := (Adj C Dᵒᵖ)ᵒᵖ

/-- `ALGD-C2-LOG-D03` (prose and footnote 2, p.4).
`C^{log(D)} := C * D`. Following footnote 2, `C^{log(D)}` is one symbol: `log(D)` is not defined
on its own. -/
abbrev LogPow : Type _ := Ast C D

end AdjCat

/-! ## 命題 2: `C * D ≅ D * C` -/

section Prop2

variable (C : Type u₁) [Category.{v₁} C] (D : Type u₂) [Category.{v₂} D]

/-- The adjunction `G.rightOp ⊣ F.leftOp : D → C^op` obtained from `F ⊣ G : C → D^op`. -/
def opAdj (X : Adj C Dᵒᵖ) : Adj D Cᵒᵖ where
  left := X.right.rightOp
  right := X.left.leftOp
  adj := Adjunction.leftOp (G := X.right.rightOp) X.adj

/-- `Adj(C, D^op) ≅ Adj(D, C^op)`: `(F ⊣ G) ↦ (G^op ⊣ F^op)`, sending `φ : F ⟶ F'` to the opposite
of its conjugate `ψ : G' ⟶ G`. -/
@[simps]
def opAdjFunctor : Adj C Dᵒᵖ ⥤ Adj D Cᵒᵖ where
  obj := opAdj C D
  map {X Y} f := Adj.homMk (NatTrans.rightOp (Adj.homEquiv X Y f))
  map_id X := by ext; simp [opAdj]
  map_comp f g := by ext; simp [opAdj]

lemma opAdj_opAdj (X : Adj C Dᵒᵖ) : opAdj D C (opAdj C D X) = X := rfl

instance opAdjFunctor_isIso : (opAdjFunctor C D).IsIso where
  faithful := ⟨fun {X Y} f g h ↦ by
    apply (Adj.homEquiv X Y).injective
    ext d
    exact Quiver.Hom.op_inj (congr_app (congrArg Adj.Hom.hom h) d.unop)⟩
  full := ⟨fun {X Y} g ↦ ⟨(Adj.homEquiv X Y).symm (NatTrans.removeRightOp g.hom), by
    ext d
    simp only [opAdjFunctor_map, Equiv.apply_symm_apply]
    rfl⟩⟩
  bijective_obj := Function.bijective_iff_has_inverse.mpr
    ⟨opAdj D C, opAdj_opAdj C D, opAdj_opAdj D C⟩

/-- The isomorphism `C * D ⟶ D * C` of 命題 2. -/
abbrev astSwap : Ast C D ⥤ Ast D C := (opAdjFunctor C D).op

/-- `ALGD-C2-LOG-02` (命題 2, p.2).
`C * D ≅ D * C`: the functor induced by `Adj(C, D^op) ≅ Adj(D, C^op)`,
`(F ⊣ G) ↦ (G^op ⊣ F^op)`, is an isomorphism of categories. -/
theorem astSwap_isIso : (astSwap C D).IsIso where
  bijective_obj := by
    refine Function.bijective_iff_has_inverse.mpr ⟨(astSwap D C).obj, fun X ↦ rfl, fun X ↦ rfl⟩

instance : (astSwap C D).IsIso := astSwap_isIso C D

end Prop2

/-! ## 命題 3: `(A × B) * C ≃ (A * C) × (B * C)` -/

section Prop3

variable (A : Type u₁) [Category.{v₁} A] (B : Type u₂) [Category.{v₂} B]

/-- `L₀ : A → A × B`, `a ↦ (a, 0)`. -/
abbrev inl₀ [HasInitial B] : A ⥤ A × B where
  obj a := (a, ⊥_ B)
  map f := Prod.mkHom f (𝟙 (⊥_ B))

/-- `L₁ : B → A × B`, `b ↦ (0, b)`. -/
abbrev inr₀ [HasInitial A] : B ⥤ A × B where
  obj b := (⊥_ A, b)
  map f := Prod.mkHom (𝟙 (⊥_ A)) f

/-- `L₀ ⊣ P₀`, where `P₀ : A × B → A` is the projection (proof of 命題 3). -/
def inl₀Adj [HasInitial B] : inl₀ A B ⊣ CategoryTheory.Prod.fst A B :=
  Adjunction.mkOfHomEquiv
    { homEquiv := fun _ x ↦
        { toFun := fun f ↦ f.1
          invFun := fun g ↦ (g, initial.to x.2)
          left_inv := fun _ ↦ Prod.hom_ext rfl (initial.hom_ext _ _)
          right_inv := fun _ ↦ rfl }
      homEquiv_naturality_left_symm := fun _ _ ↦ Prod.hom_ext rfl (initial.hom_ext _ _)
      homEquiv_naturality_right := fun _ _ ↦ rfl }

/-- `L₁ ⊣ P₁`, where `P₁ : A × B → B` is the projection (proof of 命題 3). -/
def inr₀Adj [HasInitial A] : inr₀ A B ⊣ CategoryTheory.Prod.snd A B :=
  Adjunction.mkOfHomEquiv
    { homEquiv := fun _ x ↦
        { toFun := fun f ↦ f.2
          invFun := fun g ↦ (initial.to x.1, g)
          left_inv := fun _ ↦ Prod.hom_ext (initial.hom_ext _ _) rfl
          right_inv := fun _ ↦ rfl }
      homEquiv_naturality_left_symm := fun _ _ ↦ Prod.hom_ext (initial.hom_ext _ _) rfl
      homEquiv_naturality_right := fun _ _ ↦ rfl }

variable {A B}

/-- The coproduct injection `(a, 0) → (a, b)` in `A × B`. -/
def pinl [HasInitial B] (p : A × B) : (inl₀ A B).obj p.1 ⟶ p := (𝟙 p.1, initial.to p.2)

/-- The coproduct injection `(0, b) → (a, b)` in `A × B`. -/
def pinr [HasInitial A] (p : A × B) : (inr₀ A B).obj p.2 ⟶ p := (initial.to p.1, 𝟙 p.2)

lemma pinl_comp [HasInitial B] {p q : A × B} (f : p ⟶ q) :
    pinl p ≫ f = (inl₀ A B).map f.1 ≫ pinl q :=
  Prod.hom_ext ((Category.id_comp f.1).trans (Category.comp_id f.1).symm) (initial.hom_ext _ _)

lemma pinr_comp [HasInitial A] {p q : A × B} (f : p ⟶ q) :
    pinr p ≫ f = (inr₀ A B).map f.2 ≫ pinr q :=
  Prod.hom_ext (initial.hom_ext _ _) ((Category.id_comp f.2).trans (Category.comp_id f.2).symm)

lemma pinl_self [HasInitial B] (a : A) : pinl ((inl₀ A B).obj a) = 𝟙 _ :=
  Prod.hom_ext rfl (initial.hom_ext _ _)

lemma pinr_self [HasInitial A] (b : B) : pinr ((inr₀ A B).obj b) = 𝟙 _ :=
  Prod.hom_ext (initial.hom_ext _ _) rfl

variable [HasInitial A] [HasInitial B]

/-- `(a, b)` is the coproduct of `(a, 0)` and `(0, b)` when `A` and `B` have initial objects. -/
def pairCofanIsColimit (p : A × B) : IsColimit (BinaryCofan.mk (pinl p) (pinr p)) :=
  BinaryCofan.IsColimit.mk _ (fun f g ↦ (f.1, g.2))
    (fun f _ ↦ Prod.hom_ext (Category.id_comp f.1) (initial.hom_ext _ _))
    (fun _ g ↦ Prod.hom_ext (initial.hom_ext _ _) (Category.id_comp g.2))
    (fun _ _ m h₁ h₂ ↦ Prod.hom_ext (by rw [← h₁]; exact (Category.id_comp m.1).symm)
      (by rw [← h₂]; exact (Category.id_comp m.2).symm))

variable {E : Type u₃} [Category.{v₃} E]

/-- A left adjoint `L : A × B → E` sends the coproduct `(a, 0) → (a, b) ← (0, b)` to a coproduct. -/
def mapPairCofanIsColimit (X : Adj (A × B) E) (p : A × B) :
    IsColimit (BinaryCofan.mk (X.left.map (pinl p)) (X.left.map (pinr p))) :=
  haveI := X.adj.leftAdjoint_preservesColimits
  (isColimitMapCoconeBinaryCofanEquiv X.left (pinl p) (pinr p)).1
    (isColimitOfPreserves X.left (pairCofanIsColimit p))

variable (A B E) in
/-- The functor `X : Adj(A × B, E) → Adj(A, E) × Adj(B, E)`,
`(L ⊣ R) ↦ ⟨L L₀ ⊣ P₀ R, L L₁ ⊣ P₁ R⟩` (proof of 命題 3). -/
@[simps]
def restrictPair : Adj (A × B) E ⥤ Adj A E × Adj B E where
  obj X := (⟨inl₀ A B ⋙ X.left, X.right ⋙ CategoryTheory.Prod.fst A B, (inl₀Adj A B).comp X.adj⟩,
    ⟨inr₀ A B ⋙ X.left, X.right ⋙ CategoryTheory.Prod.snd A B, (inr₀Adj A B).comp X.adj⟩)
  map f := (Adj.homMk (whiskerLeft _ f.hom), Adj.homMk (whiskerLeft _ f.hom))

instance : (restrictPair A B E).Faithful where
  map_injective {X Y} f g h := by
    ext p
    apply BinaryCofan.IsColimit.hom_ext (mapPairCofanIsColimit X p)
    · have := congr_app (congrArg Adj.Hom.hom (congrArg Prod.fst h)) p.1
      simp only [restrictPair_map, Adj.homMk_hom, whiskerLeft_app] at this
      simp only [BinaryCofan.mk_inl, NatTrans.naturality, this]
    · have := congr_app (congrArg Adj.Hom.hom (congrArg Prod.snd h)) p.2
      simp only [restrictPair_map, Adj.homMk_hom, whiskerLeft_app] at this
      simp only [BinaryCofan.mk_inr, NatTrans.naturality, this]

section Full

variable {X Y : Adj (A × B) E} (g₀ : inl₀ A B ⋙ X.left ⟶ inl₀ A B ⋙ Y.left)
  (g₁ : inr₀ A B ⋙ X.left ⟶ inr₀ A B ⋙ Y.left)

/-- The component at `(a, b)` of the transformation `L ⟶ L'` glued from transformations on
`A × 0` and `0 × B`. -/
def liftPairApp (p : A × B) : X.left.obj p ⟶ Y.left.obj p :=
  (BinaryCofan.IsColimit.desc' (mapPairCofanIsColimit X p) (g₀.app p.1 ≫ Y.left.map (pinl p))
    (g₁.app p.2 ≫ Y.left.map (pinr p))).1

@[reassoc]
lemma liftPairApp_inl (p : A × B) :
    X.left.map (pinl p) ≫ liftPairApp g₀ g₁ p = g₀.app p.1 ≫ Y.left.map (pinl p) :=
  (BinaryCofan.IsColimit.desc' (mapPairCofanIsColimit X p) _ _).2.1

@[reassoc]
lemma liftPairApp_inr (p : A × B) :
    X.left.map (pinr p) ≫ liftPairApp g₀ g₁ p = g₁.app p.2 ≫ Y.left.map (pinr p) :=
  (BinaryCofan.IsColimit.desc' (mapPairCofanIsColimit X p) _ _).2.2

/-- The transformation `L ⟶ L'` glued from transformations on `A × 0` and `0 × B`. -/
def liftPair : X.left ⟶ Y.left where
  app := liftPairApp g₀ g₁
  naturality p q f := by
    apply BinaryCofan.IsColimit.hom_ext (mapPairCofanIsColimit X p)
    · have h := g₀.naturality f.1
      simp only [Functor.comp_map] at h
      change X.left.map (pinl p) ≫ X.left.map f ≫ liftPairApp g₀ g₁ q =
        X.left.map (pinl p) ≫ liftPairApp g₀ g₁ p ≫ Y.left.map f
      rw [← X.left.map_comp_assoc, pinl_comp, X.left.map_comp_assoc, liftPairApp_inl,
        reassoc_of% h, ← Y.left.map_comp, ← pinl_comp, Y.left.map_comp, liftPairApp_inl_assoc]
    · have h := g₁.naturality f.2
      simp only [Functor.comp_map] at h
      change X.left.map (pinr p) ≫ X.left.map f ≫ liftPairApp g₀ g₁ q =
        X.left.map (pinr p) ≫ liftPairApp g₀ g₁ p ≫ Y.left.map f
      rw [← X.left.map_comp_assoc, pinr_comp, X.left.map_comp_assoc, liftPairApp_inr,
        reassoc_of% h, ← Y.left.map_comp, ← pinr_comp, Y.left.map_comp, liftPairApp_inr_assoc]

lemma whiskerLeft_inl₀_liftPair : whiskerLeft (inl₀ A B) (liftPair g₀ g₁) = g₀ := by
  ext a
  have := liftPairApp_inl g₀ g₁ ((inl₀ A B).obj a)
  rw [pinl_self, X.left.map_id, Y.left.map_id, Category.id_comp] at this
  exact this.trans (Category.comp_id _)

lemma whiskerLeft_inr₀_liftPair : whiskerLeft (inr₀ A B) (liftPair g₀ g₁) = g₁ := by
  ext b
  have := liftPairApp_inr g₀ g₁ ((inr₀ A B).obj b)
  rw [pinr_self, X.left.map_id, Y.left.map_id, Category.id_comp] at this
  exact this.trans (Category.comp_id _)

end Full

instance : (restrictPair A B E).Full where
  map_surjective {X Y} g := ⟨Adj.homMk (liftPair g.1.hom g.2.hom), by
    refine Prod.ext (Adj.hom_ext ?_) (Adj.hom_ext ?_)
    · exact whiskerLeft_inl₀_liftPair _ _
    · exact whiskerLeft_inr₀_liftPair _ _⟩

section EssSurj

variable [HasBinaryCoproducts E]

omit [HasInitial A] [HasInitial B] in
/-- `L = ⨿ ∘ (L₀ × L₁) : A × B → E`, `(a, b) ↦ L₀ a ⨿ L₁ b`. -/
abbrev pairLeft (X₀ : Adj A E) (X₁ : Adj B E) : A × B ⥤ E where
  obj p := X₀.left.obj p.1 ⨿ X₁.left.obj p.2
  map f := coprod.map (X₀.left.map f.1) (X₁.left.map f.2)

omit [HasInitial A] [HasInitial B] in
/-- `Hom_E(L₀ a ⨿ L₁ b, e) ≅ Hom_{A × B}((a, b), (R₀ e, R₁ e))`. -/
@[simps]
def pairHomEquiv (X₀ : Adj A E) (X₁ : Adj B E) (p : A × B) (e : E) :
    ((pairLeft X₀ X₁).obj p ⟶ e) ≃ (p ⟶ (X₀.right.prod' X₁.right).obj e) where
  toFun h := Prod.mkHom (X₀.adj.homEquiv _ _ (coprod.inl ≫ h))
    (X₁.adj.homEquiv _ _ (coprod.inr ≫ h))
  invFun k := coprod.desc ((X₀.adj.homEquiv _ _).symm k.1) ((X₁.adj.homEquiv _ _).symm k.2)
  left_inv h := by apply coprod.hom_ext <;> simp
  right_inv k := Prod.hom_ext (by simp) (by simp)

omit [HasInitial A] [HasInitial B] in
lemma pairHomEquiv_naturality_left_symm (X₀ : Adj A E) (X₁ : Adj B E) {p' p : A × B} {e : E}
    (f : p' ⟶ p) (k : p ⟶ (X₀.right.prod' X₁.right).obj e) :
    (pairHomEquiv X₀ X₁ p' e).symm (f ≫ k) =
      (pairLeft X₀ X₁).map f ≫ (pairHomEquiv X₀ X₁ p e).symm k := by
  rw [pairHomEquiv_symm_apply, pairHomEquiv_symm_apply, coprod.map_desc]
  exact congrArg₂ coprod.desc (X₀.adj.homEquiv_naturality_left_symm f.1 k.1)
    (X₁.adj.homEquiv_naturality_left_symm f.2 k.2)

omit [HasInitial A] [HasInitial B] in
lemma pairHomEquiv_naturality_right (X₀ : Adj A E) (X₁ : Adj B E) {p : A × B} {e e' : E}
    (h : (pairLeft X₀ X₁).obj p ⟶ e) (g : e ⟶ e') :
    pairHomEquiv X₀ X₁ p e' (h ≫ g) =
      pairHomEquiv X₀ X₁ p e h ≫ (X₀.right.prod' X₁.right).map g :=
  Prod.hom_ext
    ((congrArg (X₀.adj.homEquiv _ _) (Category.assoc _ _ _).symm).trans
      (X₀.adj.homEquiv_naturality_right _ _))
    ((congrArg (X₁.adj.homEquiv _ _) (Category.assoc _ _ _).symm).trans
      (X₁.adj.homEquiv_naturality_right _ _))

omit [HasInitial A] [HasInitial B] in
/-- The functor `Y` of the proof of 命題 3 on objects:
`⟨L₀ ⊣ R₀, L₁ ⊣ R₁⟩ ↦ (⨿ ∘ (L₀ × L₁) ⊣ (R₀ × R₁) ∘ Δ)`. -/
def pairAdj (X₀ : Adj A E) (X₁ : Adj B E) : Adj (A × B) E where
  left := pairLeft X₀ X₁
  right := X₀.right.prod' X₁.right
  adj := Adjunction.mkOfHomEquiv
    { homEquiv := pairHomEquiv X₀ X₁
      homEquiv_naturality_left_symm := pairHomEquiv_naturality_left_symm X₀ X₁
      homEquiv_naturality_right := pairHomEquiv_naturality_right X₀ X₁ }

omit [HasInitial A] [HasInitial B] [HasBinaryCoproducts E] in
/-- A left adjoint sends an initial object to an initial object. -/
def isInitialLeftObj {D : Type u₂} [Category.{v₂} D] [HasInitial D] (X : Adj D E) :
    IsInitial (X.left.obj (⊥_ D)) :=
  haveI := X.adj.leftAdjoint_preservesColimits
  IsInitial.isInitialObj X.left _ initialIsInitial

omit [HasInitial A] [HasInitial B] in
/-- `x ⨿ i ≅ x` for an initial object `i`. -/
@[simps]
def coprodIsInitialIso {x i : E} (hi : IsInitial i) : x ⨿ i ≅ x where
  hom := coprod.desc (𝟙 x) (hi.to x)
  inv := coprod.inl
  hom_inv_id := by
    apply coprod.hom_ext
    · simp
    · exact hi.hom_ext _ _

omit [HasInitial A] [HasInitial B] in
/-- `i ⨿ x ≅ x` for an initial object `i`. -/
@[simps]
def isInitialCoprodIso {x i : E} (hi : IsInitial i) : i ⨿ x ≅ x where
  hom := coprod.desc (hi.to x) (𝟙 x)
  inv := coprod.inr
  hom_inv_id := by
    apply coprod.hom_ext
    · exact hi.hom_ext _ _
    · simp

/-- `L L₀ ≅ L₀'` for `L = ⨿ ∘ (L₀' × L₁')`, since `L₁'(0)` is initial. -/
def pairLeftInl₀Iso (X₀ : Adj A E) (X₁ : Adj B E) : inl₀ A B ⋙ pairLeft X₀ X₁ ≅ X₀.left :=
  NatIso.ofComponents (fun _ ↦ coprodIsInitialIso (isInitialLeftObj X₁)) (fun f ↦ by
    simp only [Functor.comp_map]
    apply coprod.hom_ext
    · simp only [coprod.inl_map_assoc, coprodIsInitialIso_hom, coprod.inl_desc,
        coprod.inl_desc_assoc, Category.comp_id, Category.id_comp]
    · exact (isInitialLeftObj X₁).hom_ext _ _)

/-- `L L₁ ≅ L₁'` for `L = ⨿ ∘ (L₀' × L₁')`, since `L₀'(0)` is initial. -/
def pairLeftInr₀Iso (X₀ : Adj A E) (X₁ : Adj B E) : inr₀ A B ⋙ pairLeft X₀ X₁ ≅ X₁.left :=
  NatIso.ofComponents (fun _ ↦ isInitialCoprodIso (isInitialLeftObj X₀)) (fun f ↦ by
    simp only [Functor.comp_map]
    apply coprod.hom_ext
    · exact (isInitialLeftObj X₀).hom_ext _ _
    · simp only [coprod.inr_map_assoc, isInitialCoprodIso_hom, coprod.inr_desc,
        coprod.inr_desc_assoc, Category.comp_id, Category.id_comp])

/-- `X Y ⟨L₀ ⊣ R₀, L₁ ⊣ R₁⟩ ≅ ⟨L₀ ⊣ R₀, L₁ ⊣ R₁⟩` (proof of 命題 3). -/
def restrictPairAdjIso (X₀ : Adj A E) (X₁ : Adj B E) :
    (restrictPair A B E).obj (pairAdj X₀ X₁) ≅ (X₀, X₁) where
  hom := ((Adj.isoMk (pairLeftInl₀Iso X₀ X₁)).hom, (Adj.isoMk (pairLeftInr₀Iso X₀ X₁)).hom)
  inv := ((Adj.isoMk (pairLeftInl₀Iso X₀ X₁)).inv, (Adj.isoMk (pairLeftInr₀Iso X₀ X₁)).inv)
  hom_inv_id := Prod.ext (Iso.hom_inv_id _) (Iso.hom_inv_id _)
  inv_hom_id := Prod.ext (Iso.inv_hom_id _) (Iso.inv_hom_id _)

instance : (restrictPair A B E).EssSurj where
  mem_essImage Z := ⟨pairAdj Z.1 Z.2, ⟨restrictPairAdjIso Z.1 Z.2⟩⟩

instance : (restrictPair A B E).IsEquivalence where

end EssSurj

variable (A B)

/-- `Adj(A × B, E) ≃ Adj(A, E) × Adj(B, E)` when `A` and `B` have initial objects and `E` has
binary coproducts (proof of 命題 3). -/
def adjProdEquiv (E : Type u₃) [Category.{v₃} E] [HasBinaryCoproducts E] :
    Adj (A × B) E ≌ Adj A E × Adj B E :=
  (restrictPair A B E).asEquivalence

/-- The equivalence `(A × B) * C ≃ (A * C) × (B * C)` of 命題 3. -/
def astProdEquiv (C : Type u₃) [Category.{v₃} C] [HasBinaryProducts C] :
    Ast (A × B) C ≌ Ast A C × Ast B C :=
  (adjProdEquiv A B Cᵒᵖ).op.trans (prodOpEquiv _)

/-- `ALGD-C2-LOG-03` (命題 3, p.2–4).
If `A` and `B` have initial objects and `C` has binary products, then
`(A × B) * C ≃ (A * C) × (B * C)`. The proof reduces it to `Adj(A × B, C') ≃ Adj(A, C') × Adj(B, C')`
for `C' = C^op`, which has binary coproducts (`adjProdEquiv`, via `restrictPair` and `pairAdj`). -/
theorem ast_prod_equiv (C : Type u₃) [Category.{v₃} C] [HasBinaryProducts C] :
    Nonempty (Ast (A × B) C ≌ Ast A C × Ast B C) :=
  ⟨astProdEquiv A B C⟩

end Prop3

/-! ## 命題 4: `A^{log(B × C)} ≃ A^{log(B)} × A^{log(C)}` -/

section Prop4

variable (A : Type u₁) [Category.{v₁} A] (B : Type u₂) [Category.{v₂} B]
  (C : Type u₃) [Category.{v₃} C]

/-- The equivalence `A^{log(B × C)} ≃ A^{log(B)} × A^{log(C)}` of 命題 4, composed from
命題 2 and 命題 3. -/
def logPowProdEquiv [HasBinaryProducts A] [HasInitial B] [HasInitial C] :
    LogPow A (B × C) ≌ LogPow A B × LogPow A C :=
  (astSwap A (B × C)).asEquivalence.trans ((astProdEquiv B C A).trans
    ((astSwap B A).asEquivalence.prod (astSwap C A).asEquivalence))

/-- `ALGD-C2-LOG-04` (命題 4, p.4).
If `A` has binary products and `B`, `C` have initial objects, then
`A^{log(B × C)} ≃ A^{log(B)} × A^{log(C)}`, by 命題 2 and 命題 3. -/
theorem logPow_prod_equiv [HasBinaryProducts A] [HasInitial B] [HasInitial C] :
    Nonempty (LogPow A (B × C) ≌ LogPow A B × LogPow A C) :=
  ⟨logPowProdEquiv A B C⟩

end Prop4

/-! ## 命題 5 and 命題 6: `A^{log(𝟙)} ≃ 𝟙` and `A^{log(𝟘)} = 𝟘` -/

section Prop56

/-- A category with an object `x₀`, a morphism between any two objects, and at most one, is
equivalent to `𝟙`. -/
@[simps]
def equivPUnitOfThin {X : Type u} [Category.{v} X] (x₀ : X) (hom : ∀ x y : X, x ⟶ y)
    [∀ x y : X, Subsingleton (x ⟶ y)] : X ≌ Discrete PUnit.{w + 1} where
  functor := Functor.star X
  inverse := (Functor.const _).obj x₀
  unitIso := NatIso.ofComponents
    (fun _ ↦ ⟨hom _ _, hom _ _, Subsingleton.elim _ _, Subsingleton.elim _ _⟩)
    (fun _ ↦ Subsingleton.elim _ _)
  counitIso := NatIso.ofComponents (fun _ ↦ eqToIso (Discrete.ext (Subsingleton.elim _ _)))
    (fun _ ↦ Subsingleton.elim _ _)
  functor_unitIso_comp _ := Subsingleton.elim _ _

instance (u v : (Discrete PUnit.{w + 1})ᵒᵖ) : Subsingleton (u ⟶ v) :=
  ⟨fun _ _ ↦ Quiver.Hom.unop_inj (Subsingleton.elim _ _)⟩

/-- The unique morphism between two objects of `𝟙^op`. -/
def punitOpHom (u v : (Discrete PUnit.{w + 1})ᵒᵖ) : u ⟶ v :=
  (eqToHom (Discrete.ext (Subsingleton.elim _ _) : v.unop = u.unop)).op

variable (A : Type u₁) [Category.{v₁} A]

instance (X Y : Adj A (Discrete PUnit.{w + 1})ᵒᵖ) : Subsingleton (X ⟶ Y) :=
  ⟨fun _ _ ↦ Adj.hom_ext (NatTrans.ext (funext fun _ ↦ Subsingleton.elim _ _))⟩

instance (X Y : (Adj A (Discrete PUnit.{w + 1})ᵒᵖ)ᵒᵖ) : Subsingleton (X ⟶ Y) :=
  ⟨fun _ _ ↦ Quiver.Hom.unop_inj (Subsingleton.elim _ _)⟩

/-- The morphism between any two objects of `Adj(A, 𝟙^op)`. -/
def adjPUnitHom (X Y : Adj A (Discrete PUnit.{w + 1})ᵒᵖ) : X ⟶ Y :=
  Adj.homMk { app := fun _ ↦ punitOpHom _ _, naturality := fun _ _ _ ↦ Subsingleton.elim _ _ }

/-- `! ⊣ 1 : A → 𝟙^op` for a terminal object `1` of `A` (proof of 命題 5). -/
def terminalAdj [HasTerminal A] : Adj A (Discrete PUnit.{w + 1})ᵒᵖ where
  left := (Functor.const A).obj (op ⟨⟨⟩⟩)
  right := (Functor.const _).obj (⊤_ A)
  adj := Adjunction.mkOfHomEquiv
    { homEquiv := fun a _ ↦
        { toFun := fun _ ↦ terminal.from a
          invFun := fun _ ↦ punitOpHom _ _
          left_inv := fun _ ↦ Subsingleton.elim _ _
          right_inv := fun _ ↦ terminal.hom_ext _ _ }
      homEquiv_naturality_left_symm := fun _ _ ↦ Subsingleton.elim _ _
      homEquiv_naturality_right := fun _ _ ↦ terminal.hom_ext _ _ }

/-- The equivalence `A^{log(𝟙)} ≃ 𝟙` of 命題 5. -/
def logPowPUnitEquiv [HasTerminal A] :
    LogPow A (Discrete PUnit.{w + 1}) ≌ Discrete PUnit.{w + 1} :=
  equivPUnitOfThin (op (terminalAdj A)) (fun _ _ ↦ (adjPUnitHom A _ _).op)

/-- `ALGD-C2-LOG-05` (命題 5, p.5).
If `A` has a terminal object, then `A^{log(𝟙)} ≃ 𝟙`: `Adj(A, 𝟙^op)` has the object `! ⊣ 1` and
exactly one morphism between any two objects. -/
theorem logPow_punit_equiv [HasTerminal A] :
    Nonempty (LogPow A (Discrete PUnit.{w + 1}) ≌ Discrete PUnit.{w + 1}) :=
  ⟨logPowPUnitEquiv A⟩

/-- `ALGD-C2-LOG-06` (命題 6, p.5).
If `A ≠ 𝟘` (`A` has an object), then `A^{log(𝟘)} = 𝟘`: there is no functor `A → 𝟘^op`, so
`A^{log(𝟘)}` has no objects, and the functor from `𝟘` to it is an isomorphism of categories. -/
theorem logPow_pempty [Nonempty A] :
    IsEmpty (LogPow A (Discrete PEmpty.{w + 1})) ∧
      (Functor.empty (LogPow A (Discrete PEmpty.{w + 1}))).IsIso := by
  have h : IsEmpty (LogPow A (Discrete PEmpty.{w + 1})) :=
    ⟨fun X ↦ (X.unop.left.obj (Classical.arbitrary A)).unop.as.elim⟩
  refine ⟨h, ?_⟩
  exact
    { faithful := ⟨fun {X} ↦ X.as.elim⟩
      full := ⟨fun {X} ↦ X.as.elim⟩
      bijective_obj := ⟨fun X ↦ X.as.elim, fun Y ↦ h.elim Y⟩ }

end Prop56

/-! ## 命題 7 and 命題 8: `U^{log(Set^C)} ≃ U^C` and `Set^{log(U)} ≃ U` -/

section Prop78

/-- Precomposition with an equivalence `e : X ≃ X'`: `Adj(X, V) → Adj(X', V)`,
`(L ⊣ R) ↦ (L e⁻¹ ⊣ e R)`. -/
@[simps]
def adjCongrLeft {X : Type u₁} [Category.{v₁} X] {X' : Type u₂} [Category.{v₂} X']
    {V : Type u₃} [Category.{v₃} V] (e : X ≌ X') : Adj X V ⥤ Adj X' V where
  obj Z := ⟨e.inverse ⋙ Z.left, Z.right ⋙ e.functor, e.symm.toAdjunction.comp Z.adj⟩
  map f := Adj.homMk (whiskerLeft e.inverse f.hom)

section

variable {X : Type u₁} [Category.{v₁} X] {X' : Type u₂} [Category.{v₂} X']
  {V : Type u₃} [Category.{v₃} V] (e : X ≌ X')

/-- `adjCongrLeft e` is fully faithful, since precomposition with `e⁻¹` is. -/
def adjCongrLeftFullyFaithful : (adjCongrLeft (V := V) e).FullyFaithful where
  preimage g := Adj.homMk (e.congrLeft.fullyFaithfulFunctor.preimage g.hom)
  map_preimage g := Adj.hom_ext (e.congrLeft.fullyFaithfulFunctor.map_preimage g.hom)
  preimage_map f := Adj.hom_ext (e.congrLeft.fullyFaithfulFunctor.preimage_map f.hom)

instance : (adjCongrLeft (V := V) e).Full := (adjCongrLeftFullyFaithful e).full

instance : (adjCongrLeft (V := V) e).Faithful := (adjCongrLeftFullyFaithful e).faithful

instance : (adjCongrLeft (V := V) e).EssSurj where
  mem_essImage Z := ⟨⟨e.functor ⋙ Z.left, Z.right ⋙ e.inverse, e.toAdjunction.comp Z.adj⟩,
    ⟨Adj.isoMk ((Functor.associator _ _ _).symm ≪≫ isoWhiskerRight e.counitIso Z.left ≪≫
      Functor.leftUnitor _)⟩⟩

instance : (adjCongrLeft (V := V) e).IsEquivalence where

end

variable (C : Type v) [SmallCategory C] (V : Type u) [Category.{v} V]

/-- Restriction along the Yoneda embedding, `Adj(Ĉ, V) → V^C`, `(L ⊣ R) ↦ L y`. -/
@[simps]
def restrictYoneda : Adj (Cᵒᵖ ⥤ Type v) V ⥤ (C ⥤ V) where
  obj X := yoneda ⋙ X.left
  map f := whiskerLeft yoneda f.hom

/-- Restriction along mathlib's `uliftYoneda.{v}`, which is isomorphic to `yoneda` for small
`C` (`uliftYonedaIsoYoneda`). -/
@[simps]
def restrictULiftYoneda : Adj (Cᵒᵖ ⥤ Type v) V ⥤ (C ⥤ V) where
  obj X := uliftYoneda.{v} ⋙ X.left
  map f := whiskerLeft uliftYoneda.{v} f.hom

/-- `restrictULiftYoneda ≅ restrictYoneda`. -/
def restrictULiftYonedaIso : restrictULiftYoneda C V ≅ restrictYoneda C V :=
  NatIso.ofComponents (fun X ↦ isoWhiskerRight uliftYonedaIsoYoneda X.left)
    (fun f ↦ by ext c; exact (f.hom.naturality _).symm)

variable [HasColimits V]

/-- `y†F ⊣ F†y`: the left Kan extension of `F : C → V` along the Yoneda embedding, with its right
adjoint (the universal adjunction of 「Kan拡張」). -/
def yDagger (F : C ⥤ V) : Adj (Cᵒᵖ ⥤ Type v) V where
  left := uliftYoneda.{v}.leftKanExtension F
  right := Presheaf.restrictedULiftYoneda.{v} F
  adj := Presheaf.uliftYonedaAdjunction.{v} _ (uliftYoneda.{v}.leftKanExtensionUnit F)

/-- Every left adjoint `L : Ĉ → V` is the left Kan extension of `L y` along `y`. -/
lemma left_isLeftKanExtension (X : Adj (Cᵒᵖ ⥤ Type v) V) :
    X.left.IsLeftKanExtension (𝟙 (uliftYoneda.{v} ⋙ X.left)) := by
  have := X.adj.leftAdjoint_preservesColimits
  exact Presheaf.isLeftKanExtension_of_preservesColimits X.left (Iso.refl _)

instance : (restrictULiftYoneda C V).Faithful where
  map_injective {X Y} f g h := by
    have := left_isLeftKanExtension C V X
    ext1
    exact X.left.hom_ext_of_isLeftKanExtension (𝟙 _) f.hom g.hom
      ((Category.id_comp _).trans (h.trans (Category.id_comp _).symm))

instance : (restrictULiftYoneda C V).Full where
  map_surjective {X Y} g := by
    have := left_isLeftKanExtension C V X
    exact ⟨Adj.homMk (X.left.descOfIsLeftKanExtension (𝟙 _) Y.left g),
      (Category.id_comp _).symm.trans (X.left.descOfIsLeftKanExtension_fac (𝟙 _) Y.left g)⟩

instance : (restrictULiftYoneda C V).EssSurj where
  mem_essImage F := ⟨yDagger C V F, ⟨Presheaf.isExtensionAlongULiftYoneda F⟩⟩

instance : (restrictULiftYoneda C V).IsEquivalence where

instance : (restrictYoneda C V).IsEquivalence :=
  Functor.isEquivalence_of_iso (restrictULiftYonedaIso C V)

/-- `ALGD-C2-LOG-R03` (proof of 命題 7, p.5).
For a small category `C` and a cocomplete category `V`, `Adj(Ĉ, V) ≃ V^C`: restriction along
the Yoneda embedding, `(L ⊣ R) ↦ L y`, is an equivalence, and `y† : V^C → Adj(Ĉ, V)`,
`F ↦ (y†F ⊣ F†y)`, is inverse to it on objects. -/
theorem restrictYoneda_isEquivalence :
    (restrictYoneda C V).IsEquivalence ∧
      ∀ F : C ⥤ V, Nonempty ((restrictYoneda C V).obj (yDagger C V F) ≅ F) :=
  ⟨inferInstance, fun F ↦ ⟨((restrictULiftYonedaIso C V).app (yDagger C V F)).symm ≪≫
    Presheaf.isExtensionAlongULiftYoneda F⟩⟩

variable (U : Type u) [Category.{v} U] [HasLimits U]

/-- The equivalence `U^{log(Set^C)} ≃ U^C` of 命題 7, for a complete category `U`. -/
def logPowFunctorEquiv : LogPow U (C ⥤ Type v) ≌ (C ⥤ U) :=
  ((opAdjFunctor U (C ⥤ Type v)).asEquivalence.trans
    ((adjCongrLeft ((opOpEquivalence C).congrLeft.symm)).asEquivalence.trans
      ((restrictYoneda Cᵒᵖ Uᵒᵖ).asEquivalence.trans (Functor.opUnopEquiv C U).symm))).op.trans
    (opOpEquivalence (C ⥤ U))

/-- `ALGD-C2-LOG-07` (命題 7, p.5).
For a small category `C` and a complete category `U`, `U^{log(Set^C)} ≃ U^C`. The source assumes
`U` cocomplete, but its proof applies `Adj(Ĉ, V) ≃ V^C` (R03) to `V = U^op`, which needs `U^op`
cocomplete, that is `U` complete. -/
theorem logPow_functor_equiv : Nonempty (LogPow U (C ⥤ Type v) ≌ (C ⥤ U)) :=
  ⟨logPowFunctorEquiv C U⟩

/-- The equivalence `Set^{log(U)} ≃ U` of 命題 8, for a complete category `U`. -/
def setLogPowEquiv : LogPow (Type v) U ≌ U :=
  (adjCongrLeft (V := Uᵒᵖ) Functor.equiv.symm).asEquivalence.op.trans
    ((astSwap (Discrete PUnit.{v + 1} ⥤ Type v) U).asEquivalence.trans
      ((logPowFunctorEquiv (Discrete PUnit.{v + 1}) U).trans Functor.equiv))

/-- `ALGD-C2-LOG-08` (命題 8, p.5).
For a complete category `U`, `Set^{log(U)} ≃ U`: `Set^{log(U)} ≅ U^{log(Set)}` (命題 2), and
`U^{log(Set)} ≃ U^{log(Set^1)} ≃ U^1 ≃ U` (命題 7 with `C = 1`). The source assumes `U`
cocomplete; as in 命題 7, the proof needs `U` complete. -/
theorem set_logPow_equiv : Nonempty (LogPow (Type v) U ≌ U) :=
  ⟨setLogPowEquiv U⟩

end Prop78

/-! ## The printed hypothesis of 命題 7 and 命題 8 does not suffice

The ordinals form a cocomplete category with hom-sets in `Type v` and no terminal object. For
such a `U`, `U^{log(Set^0)}` and `Set^{log(U)}` have no objects, while `U^0` and `U` have some. -/

section Counterexample

/-- The ordinals `Ordinal.{v}` ordered by `≤`, as a category with hom-sets in `Type v`. -/
structure OrdCat : Type (v + 1) where
  /-- The underlying ordinal. -/
  ord : Ordinal.{v}

instance : Category.{v} OrdCat.{v} where
  Hom a b := ULift.{v} (PLift (a.ord ≤ b.ord))
  id a := ⟨⟨le_rfl⟩⟩
  comp f g := ⟨⟨f.down.down.trans g.down.down⟩⟩

/-- The supremum of a small diagram of ordinals, as a cocone. -/
def OrdCat.supCocone {J : Type v} [SmallCategory J] (F : J ⥤ OrdCat.{v}) : Cocone F where
  pt := ⟨⨆ j, (F.obj j).ord⟩
  ι := { app := fun j ↦ ⟨⟨Ordinal.le_iSup (fun j ↦ (F.obj j).ord) j⟩⟩ }

/-- The supremum is a colimit. -/
def OrdCat.supCoconeIsColimit {J : Type v} [SmallCategory J] (F : J ⥤ OrdCat.{v}) :
    IsColimit (OrdCat.supCocone F) where
  desc s := ⟨⟨Ordinal.iSup_le fun j ↦ (s.ι.app j).down.down⟩⟩

instance : HasColimits OrdCat.{v} where
  has_colimits_of_shape _ _ :=
    { has_colimit := fun F ↦ ⟨⟨⟨_, OrdCat.supCoconeIsColimit F⟩⟩⟩ }

lemma OrdCat.not_isTerminal (t : OrdCat.{v}) (h : IsTerminal t) : False :=
  (Order.lt_succ t.ord).not_ge (h.from ⟨Order.succ t.ord⟩).down.down

/-- Every functor out of `𝟘` is initial. -/
def isInitialOfDiscretePEmpty {D : Type u} [Category.{v} D] (P : Discrete PEmpty.{w + 1} ⥤ D) :
    IsInitial P :=
  IsInitial.ofUniqueHom (fun _ ↦ { app := fun x ↦ x.as.elim, naturality := fun x ↦ x.as.elim })
    (fun _ _ ↦ NatTrans.ext (funext fun x ↦ x.as.elim))

/-- 命題 7 and 命題 8 with the printed hypothesis (`U` cocomplete) fail for `U` the ordinals. `U^{log(Set^0)}` is empty, since the right adjoint
`Set^0 → U` sends the terminal object of `(Set^0)^op` to a terminal object of `U`, while
`U^0 = 1`; and `Set^{log(U)}` is empty, since the left adjoint `Set → U^op` sends `∅` to a terminal
object of `U`, while `U` is not. -/
theorem logPow_counterexample :
    HasColimits OrdCat.{v} ∧
      ¬ Nonempty (LogPow OrdCat.{v} (Discrete PEmpty.{v + 1} ⥤ Type v) ≌
        (Discrete PEmpty.{v + 1} ⥤ OrdCat.{v})) ∧
      ¬ Nonempty (LogPow (Type v) OrdCat.{v} ≌ OrdCat.{v}) := by
  refine ⟨inferInstance, fun ⟨e⟩ ↦ ?_, fun ⟨e⟩ ↦ ?_⟩
  · let X := (e.inverse.obj (Functor.empty _)).unop
    have := X.adj.rightAdjoint_preservesLimits
    exact OrdCat.not_isTerminal _ (IsTerminal.isTerminalObj X.right _
      (isInitialOfDiscretePEmpty (Functor.empty (Type v))).op)
  · let X := (e.inverse.obj ⟨0⟩).unop
    have := X.adj.leftAdjoint_preservesColimits
    exact OrdCat.not_isTerminal _ (IsInitial.isInitialObj X.left _ Types.isInitialPEmpty).unop

end Counterexample

/-! ## Axiom audit

Each verified declaration, and the counterexample, depends only on `propext`, `Classical.choice`
and `Quot.sound`. The output is pinned with `#guard_msgs`, so `lake build` fails if it changes. -/

/-- info: 'ProjectEpisteme.AlgD.Log.sum_prod_distrib' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms ProjectEpisteme.AlgD.Log.sum_prod_distrib

/-- info: 'ProjectEpisteme.AlgD.Log.natTrans_correspondence' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms ProjectEpisteme.AlgD.Log.natTrans_correspondence

/-- info: 'ProjectEpisteme.AlgD.Log.Adj' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms ProjectEpisteme.AlgD.Log.Adj

/-- info: 'ProjectEpisteme.AlgD.Log.Adj.category' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms ProjectEpisteme.AlgD.Log.Adj.category

/-- info: 'ProjectEpisteme.AlgD.Log.Adj.homEquiv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms ProjectEpisteme.AlgD.Log.Adj.homEquiv

/-- info: 'ProjectEpisteme.AlgD.Log.Ast' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms ProjectEpisteme.AlgD.Log.Ast

/-- info: 'ProjectEpisteme.AlgD.Log.LogPow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms ProjectEpisteme.AlgD.Log.LogPow

/-- info: 'ProjectEpisteme.AlgD.Log.astSwap_isIso' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms ProjectEpisteme.AlgD.Log.astSwap_isIso

/-- info: 'ProjectEpisteme.AlgD.Log.ast_prod_equiv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms ProjectEpisteme.AlgD.Log.ast_prod_equiv

/-- info: 'ProjectEpisteme.AlgD.Log.logPow_prod_equiv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms ProjectEpisteme.AlgD.Log.logPow_prod_equiv

/-- info: 'ProjectEpisteme.AlgD.Log.logPow_punit_equiv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms ProjectEpisteme.AlgD.Log.logPow_punit_equiv

/-- info: 'ProjectEpisteme.AlgD.Log.logPow_pempty' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms ProjectEpisteme.AlgD.Log.logPow_pempty

/-- info: 'ProjectEpisteme.AlgD.Log.restrictYoneda_isEquivalence' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms ProjectEpisteme.AlgD.Log.restrictYoneda_isEquivalence

/-- info: 'ProjectEpisteme.AlgD.Log.logPow_functor_equiv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms ProjectEpisteme.AlgD.Log.logPow_functor_equiv

/-- info: 'ProjectEpisteme.AlgD.Log.set_logPow_equiv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms ProjectEpisteme.AlgD.Log.set_logPow_equiv

/-- info: 'ProjectEpisteme.AlgD.Log.logPow_counterexample' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms ProjectEpisteme.AlgD.Log.logPow_counterexample

end ProjectEpisteme.AlgD.Log

end
