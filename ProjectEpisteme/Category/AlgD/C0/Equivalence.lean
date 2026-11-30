/-
Copyright (c) 2026 Masahiko G. Yamada. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Algebra.Category.FGModuleCat.Basic
public import Mathlib.Algebra.Category.Grp.Basic
public import Mathlib.CategoryTheory.Category.Preorder
public import Mathlib.CategoryTheory.Discrete.Basic
public import Mathlib.CategoryTheory.EssentialImage
public import Mathlib.CategoryTheory.Functor.ReflectsIso.Basic
public import Mathlib.CategoryTheory.IsoCat
public import Mathlib.CategoryTheory.SingleObj
public import Mathlib.CategoryTheory.Skeletal
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.GroupTheory.GroupAction.Hom
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.Order.Antisymmetrization
public import ProjectEpisteme.Category.Basic.Subcategory

/-!
# alg-d, Chapter 0: 自然変換・圏同値 (Natural transformations and equivalence of categories)

Source: alg-d, 「全ての概念はKan拡張である」, Chapter 0, `equivalence.pdf`
(<https://alg-d.com/math/kan_extension/equivalence.pdf>), printed date 2026-08-08,
SHA-256 `9a3449da461c857326afe97fa9bfcfbb41c5febad1a4a552daf99730347bf934`,
retrieved 2026-11-26. Ledger: `docs/ledger/algd/C0-EQUIV.md`.

## Conventions

* The source composes as `g ∘ f` and writes `GF` for `F` followed by `G`; mathlib writes `f ≫ g`
  and `F ⋙ G`. So the source's `GF ≅ id_C` is `F ⋙ G ≅ 𝟭 C`.
* "`F` gives an equivalence" (there are `G` and natural isomorphisms `GF ≅ id_C`, `FG ≅ id_D`)
  and "`C ≃ D`" are stated as the existence of this data. mathlib's `C ≌ D` is data with a
  triangle law, and `Functor.IsEquivalence` is full, faithful and essentially surjective; both
  are related to the source's notion here.
* An isomorphism of categories is `Functor.IsIso` or `IsoCat`, as in 「圏論とは何か」.
* Subcategories and their inclusions are the library-layer `CategoryTheory.Subcategory`, and a
  full subcategory is mathlib's `ObjectProperty.FullSubcategory`. A skeleton in the source's
  sense is a full subcategory (`IsSkeleton`), not mathlib's quotient `Skeleton`.
* `Set` is `Type u`; `FinVect_ℝ` is `FGModuleCat ℝ`, the finite-dimensional real vector spaces.
-/

@[expose] public section

namespace ProjectEpisteme.AlgD.CatEquivalence

open CategoryTheory Functor

universe w v v₁ v₂ v₃ u u₁ u₂ u₃

variable {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D]

/-! ## 1. Natural transformations -/

/-- `ALGD-C0-EQUIV-D01`, `ALGD-SUP-KANSHORT-D02` (定義, p.2; restated as
`kan_extension_short.pdf` 定義, §2, p.2).
A natural transformation `θ : F ⇒ G` is a family `θ_a : F a → G a` with `G f ∘ θ_a = θ_b ∘ F f`
for every `f : a → b`: every `θ : F ⟶ G` has natural components, and every natural family is the
family of components of some `θ`. -/
theorem natTrans_iff {F G : C ⥤ D} :
    (∀ (θ : F ⟶ G) {a b : C} (f : a ⟶ b), θ.app a ≫ G.map f = F.map f ≫ θ.app b) ∧
      ∀ θ : ∀ a, F.obj a ⟶ G.obj a, (∀ {a b : C} (f : a ⟶ b), θ a ≫ G.map f = F.map f ≫ θ b) →
        ∃ η : F ⟶ G, ∀ a, η.app a = θ a :=
  ⟨fun θ _ _ f ↦ (θ.naturality f).symm, fun θ h ↦ ⟨⟨θ, fun _ _ f ↦ (h f).symm⟩, fun _ ↦ rfl⟩⟩

/-- `ALGD-C0-EQUIV-D02` (定義, p.2).
A natural transformation is a natural isomorphism when every component is an isomorphism; this is
the same as being an isomorphism in the functor category. `F ≅ G` (naturally isomorphic) means
that some natural isomorphism `F ⇒ G` exists. -/
theorem natIso_iff {F G : C ⥤ D} :
    (∀ θ : F ⟶ G, IsIso θ ↔ ∀ a, IsIso (θ.app a)) ∧
      (Nonempty (F ≅ G) ↔ ∃ θ : F ⟶ G, ∀ a, IsIso (θ.app a)) := by
  refine ⟨fun θ ↦ NatTrans.isIso_iff_isIso_app θ, ⟨fun ⟨e⟩ ↦ ⟨e.hom, fun _ ↦ inferInstance⟩, ?_⟩⟩
  rintro ⟨θ, h⟩
  have : IsIso θ := (NatTrans.isIso_iff_isIso_app θ).2 h
  exact ⟨asIso θ⟩

/-! ## 2. Equivalence of categories -/

/-- `ALGD-C0-EQUIV-D03` (定義, p.5).
`C ≃ D`: there are functors `F : C → D`, `G : D → C` and natural isomorphisms `GF ≅ id_C` and
`FG ≅ id_D`. This holds exactly when mathlib's `C ≌ D` is inhabited; and a given `F` gives an
equivalence exactly when it is mathlib's `Functor.IsEquivalence`. -/
theorem equivalence_iff :
    (Nonempty (C ≌ D) ↔ ∃ (F : C ⥤ D) (G : D ⥤ C), Nonempty (F ⋙ G ≅ 𝟭 C) ∧
      Nonempty (G ⋙ F ≅ 𝟭 D)) ∧
      ∀ F : C ⥤ D, (∃ G : D ⥤ C, Nonempty (F ⋙ G ≅ 𝟭 C) ∧ Nonempty (G ⋙ F ≅ 𝟭 D)) ↔
        F.IsEquivalence := by
  have key : ∀ F : C ⥤ D, (∃ G : D ⥤ C, Nonempty (F ⋙ G ≅ 𝟭 C) ∧ Nonempty (G ⋙ F ≅ 𝟭 D)) ↔
      F.IsEquivalence := by
    intro F
    constructor
    · rintro ⟨G, ⟨η⟩, ⟨ε⟩⟩
      exact (CategoryTheory.Equivalence.mk F G η.symm ε).isEquivalence_functor
    · intro _
      exact ⟨F.asEquivalence.inverse, ⟨F.asEquivalence.unitIso.symm⟩,
        ⟨F.asEquivalence.counitIso⟩⟩
  refine ⟨⟨fun ⟨e⟩ ↦ ⟨e.functor, (key e.functor).2 inferInstance⟩, fun ⟨F, h⟩ ↦ ?_⟩, key⟩
  have := (key F).1 h
  exact ⟨F.asEquivalence⟩

/-- A functor is essentially injective when `F a ≅ F b` implies `a ≅ b`. -/
def EssInjective (F : C ⥤ D) : Prop :=
  ∀ a b : C, Nonempty (F.obj a ≅ F.obj b) → Nonempty (a ≅ b)

/-- `ALGD-C0-EQUIV-D04` (定義, pp.5–6).
For `F : C → D`: (1) faithful: `F : Hom(a, b) → Hom(F a, F b)` is injective; (2) full: it is
surjective; (3) fully faithful: faithful and full; (4) conservative: `F f` iso implies `f` iso
(mathlib's `ReflectsIsomorphisms`); (5) essentially injective: `F a ≅ F b` implies `a ≅ b`
(`EssInjective`); (6) essentially surjective: every `d` is isomorphic to some `F c`. -/
theorem functor_properties (F : C ⥤ D) :
    (F.Faithful ↔ ∀ a b : C, Function.Injective (F.map : (a ⟶ b) → _)) ∧
      (F.Full ↔ ∀ a b : C, Function.Surjective (F.map : (a ⟶ b) → _)) ∧
      (Nonempty F.FullyFaithful ↔ F.Full ∧ F.Faithful) ∧
      (F.ReflectsIsomorphisms ↔ ∀ {a b : C} (f : a ⟶ b), IsIso (F.map f) → IsIso f) ∧
      (EssInjective F ↔ ∀ a b : C, Nonempty (F.obj a ≅ F.obj b) → Nonempty (a ≅ b)) ∧
      (F.EssSurj ↔ ∀ d : D, ∃ c : C, Nonempty (F.obj c ≅ d)) := by
  refine ⟨⟨fun _ _ _ ↦ F.map_injective, fun h ↦ ⟨fun {a b} ↦ h a b⟩⟩,
    ⟨fun _ _ _ ↦ F.map_surjective, fun h ↦ ⟨fun {a b} ↦ h a b⟩⟩,
    ⟨fun ⟨h⟩ ↦ ⟨h.full, h.faithful⟩, fun ⟨_, _⟩ ↦ ⟨FullyFaithful.ofFullyFaithful F⟩⟩,
    ⟨fun _ _ _ f _ ↦ isIso_of_reflects_iso f F, fun h ↦ ⟨fun f _ ↦ h f inferInstance⟩⟩,
    Iff.rfl, ⟨fun _ d ↦ EssSurj.mem_essImage (F := F) d, fun h ↦ ⟨fun d ↦ h d⟩⟩⟩

/-- `ALGD-C0-EQUIV-R01` (prose after 定義, p.6).
Conservative and essentially injective differ: the forgetful functor `U : Grp → Set` is
conservative, but `U(ℤ/4) ≅ U((ℤ/2)²)` (both have four elements) while `ℤ/4 ≇ (ℤ/2)²`. -/
theorem forget_grp_conservative_not_essInjective :
    (forget GrpCat.{0}).ReflectsIsomorphisms ∧ ¬ EssInjective (forget GrpCat.{0}) := by
  refine ⟨inferInstance, fun h ↦ ?_⟩
  let A := GrpCat.of (Multiplicative (ZMod 4))
  let B := GrpCat.of (Multiplicative (ZMod 2 × ZMod 2))
  obtain ⟨e⟩ := h A B ⟨Equiv.toIso (show Multiplicative (ZMod 4) ≃
    Multiplicative (ZMod 2 × ZMod 2) from (finProdFinEquiv (m := 2) (n := 2)).symm)⟩
  let φ : Multiplicative (ZMod 4) ≃* Multiplicative (ZMod 2 × ZMod 2) := e.groupIsoToMulEquiv
  let ψ : ZMod 4 ≃+ ZMod 2 × ZMod 2 := AddEquiv.toMultiplicative.symm φ
  have hsq : ∀ y : ZMod 2 × ZMod 2, y + y = 0 := by decide
  have h2 : ψ 2 = ψ 0 := by
    rw [_root_.map_zero, show (2 : ZMod 4) = 1 + 1 from rfl, _root_.map_add]
    exact hsq _
  exact absurd (ψ.injective h2) (by decide)

/-- `ALGD-C0-EQUIV-04` (命題 4, p.6).
A fully faithful functor is conservative. -/
theorem conservative_of_fullyFaithful (F : C ⥤ D) [F.Full] [F.Faithful] :
    F.ReflectsIsomorphisms :=
  inferInstance

/-- `ALGD-C0-EQUIV-05` (命題 5, p.6).
A full and conservative functor is essentially injective: from an isomorphism `f : F a → F b`,
fullness gives `g : a → b` with `F g = f`, and `g` is an isomorphism because `F` is
conservative. -/
theorem essInjective_of_full_conservative (F : C ⥤ D) [F.Full] [F.ReflectsIsomorphisms] :
    EssInjective F := by
  rintro a b ⟨e⟩
  have : IsIso (F.map (F.preimage e.hom)) := by
    rw [F.map_preimage]
    infer_instance
  have := isIso_of_reflects_iso (F.preimage e.hom) F
  exact ⟨asIso (F.preimage e.hom)⟩

/-- `ALGD-C0-EQUIV-06` (系 6, p.6).
A fully faithful functor is essentially injective (命題 4 and 命題 5). -/
theorem essInjective_of_fullyFaithful (F : C ⥤ D) [F.Full] [F.Faithful] : EssInjective F :=
  essInjective_of_full_conservative F

/-- `ALGD-C0-EQUIV-07` (命題 7, pp.6–7).
For `F : A → B` and `G : B → C`: if `F` and `G` are faithful (full, essentially surjective), so
is `GF`. -/
theorem comp_properties {E : Type u₃} [Category.{v₃} E] (F : C ⥤ D) (G : D ⥤ E) :
    (F.Faithful → G.Faithful → (F ⋙ G).Faithful) ∧ (F.Full → G.Full → (F ⋙ G).Full) ∧
      (F.EssSurj → G.EssSurj → (F ⋙ G).EssSurj) :=
  ⟨fun _ _ ↦ inferInstance, fun _ _ ↦ inferInstance, fun _ _ ↦ inferInstance⟩

/-- `ALGD-C0-EQUIV-08` (定理 8, p.7).
A functor `F : C → D` gives an equivalence (there are `G` and natural isomorphisms `GF ≅ id_C`,
`FG ≅ id_D`) if and only if `F` is fully faithful and essentially surjective. -/
theorem givesEquivalence_iff (F : C ⥤ D) :
    (∃ G : D ⥤ C, Nonempty (F ⋙ G ≅ 𝟭 C) ∧ Nonempty (G ⋙ F ≅ 𝟭 D)) ↔
      F.Full ∧ F.Faithful ∧ F.EssSurj := by
  rw [equivalence_iff.2 F]
  exact ⟨fun h ↦ ⟨h.full, h.faithful, h.essSurj⟩, fun ⟨_, _, _⟩ ↦ {}⟩

/-- `ALGD-C0-EQUIV-09` (系 9, p.10).
If `A ≃ B` and `B ≃ C`, then `A ≃ C`. -/
theorem equivalence_trans {E : Type u₃} [Category.{v₃} E] (e : Nonempty (C ≌ D))
    (e' : Nonempty (D ≌ E)) : Nonempty (C ≌ E) :=
  e.elim fun e ↦ e'.elim fun e' ↦ ⟨e.trans e'⟩

/-- `ALGD-C0-EQUIV-14` (命題 14, p.11).
A functor `F : C → D` is an isomorphism of categories (there is `G` with `GF = id_C` and
`FG = id_D`) if and only if it is fully faithful and bijective on objects. -/
theorem isoCat_iff (F : C ⥤ D) :
    (∃ G : D ⥤ C, F ⋙ G = 𝟭 C ∧ G ⋙ F = 𝟭 D) ↔
      F.Full ∧ F.Faithful ∧ Function.Bijective F.obj := by
  constructor
  · rintro ⟨G, h₁, h₂⟩
    have := (IsoCat.isIso_functor ⟨F, G, h₁.symm, h₂⟩)
    exact ⟨this.full, this.faithful, this.bijective_obj⟩
  · rintro ⟨_, _, h⟩
    have : F.IsIso := { bijective_obj := h }
    exact ⟨F.strictInv, F.asIsomorphism.unit_eq.symm, F.asIsomorphism.counit_eq⟩

/-- `ALGD-C0-EQUIV-15` (命題 15, p.11).
If `F ≅ G` naturally and `F` is faithful (full, essentially surjective), so is `G`. -/
theorem properties_of_natIso {F G : C ⥤ D} (θ : F ≅ G) :
    (F.Faithful → G.Faithful) ∧ (F.Full → G.Full) ∧ (F.EssSurj → G.EssSurj) :=
  ⟨fun _ ↦ Faithful.of_iso θ, fun _ ↦ Full.of_iso θ, fun _ ↦ essSurj_of_iso θ⟩

/-! ## 2.3 Skeletons -/

/-- `ALGD-C0-EQUIV-D05` (定義, p.12).
The inclusion functor of a subcategory `C ⊂ D` sends `a` to `a` and `f` to `f`. -/
theorem inclusion_functor (P : ObjectProperty D) (W : MorphismProperty D) [W.IsMultiplicative] :
    (∀ a : Subcategory P W, (Subcategory.ι P W).obj a = a.obj) ∧
      ∀ {a b : Subcategory P W} (f : a ⟶ b), (Subcategory.ι P W).map f = f.hom :=
  ⟨fun _ ↦ rfl, fun _ ↦ rfl⟩

/-- `ALGD-C0-EQUIV-R02` (prose after 定義, p.12).
The inclusion functor of a subcategory is faithful, and it is full exactly when the subcategory
is full. -/
theorem inclusion_faithful_full_iff (P : ObjectProperty D) (W : MorphismProperty D)
    [W.IsMultiplicative] :
    (Subcategory.ι P W).Faithful ∧
      ((Subcategory.ι P W).Full ↔ ∀ (a b : D), P a → P b → ∀ g : a ⟶ b, W g) :=
  ⟨inferInstance, Subcategory.full_ι_iff P W⟩

/-- `ALGD-C0-EQUIV-16` (命題 16, p.12).
If `C ⊂ D` is a full subcategory such that every `d ∈ D` is isomorphic to some `c ∈ C`, then the
inclusion gives an equivalence, so `C ≃ D`. -/
theorem isEquivalence_ι (P : ObjectProperty D)
    (h : ∀ d : D, ∃ c : P.FullSubcategory, Nonempty (P.ι.obj c ≅ d)) :
    P.ι.IsEquivalence ∧ Nonempty (P.FullSubcategory ≌ D) := by
  have : P.ι.EssSurj := ⟨fun d ↦ h d⟩
  have : P.ι.IsEquivalence := {}
  exact ⟨this, ⟨P.ι.asEquivalence⟩⟩

/-- `ALGD-C0-EQUIV-D06` (定義, p.13).
`C` is skeletal when `a ≅ b` implies `a = b`: mathlib's `Skeletal`. -/
theorem skeletal_iff : Skeletal C ↔ ∀ a b : C, Nonempty (a ≅ b) → a = b :=
  ⟨fun h _ _ e ↦ h e, fun h _ _ e ↦ h _ _ e⟩

/-- `ALGD-C0-EQUIV-D07` (定義, p.13).
A skeleton of `C` is a skeletal full subcategory `S ⊂ C` (given by a property `P` of objects)
such that every `c ∈ C` is isomorphic to some `s ∈ S`. -/
def IsSkeleton (P : ObjectProperty C) : Prop :=
  Skeletal P.FullSubcategory ∧ ∀ c : C, ∃ s : P.FullSubcategory, Nonempty (P.ι.obj s ≅ c)

/-- `ALGD-C0-EQUIV-R03` (prose after 定義, p.13).
If `S ⊂ C` is a skeleton, then `S ≃ C`, by 命題 16. -/
theorem equivalence_of_isSkeleton {P : ObjectProperty C} (h : IsSkeleton P) :
    Nonempty (P.FullSubcategory ≌ C) :=
  (isEquivalence_ι P h.2).2

/-- An equivalence between skeletal categories is an isomorphism of categories. -/
theorem isIso_of_skeletal {A : Type u} [Category.{v} A] {B : Type w} [Category.{v₃} B]
    (e : A ≌ B) (hA : Skeletal A) (hB : Skeletal B) : e.functor.IsIso where
  bijective_obj := by
    refine ⟨fun _ _ h ↦ hA ⟨e.fullyFaithfulFunctor.preimageIso (eqToIso h)⟩, fun b ↦ ?_⟩
    exact ⟨e.inverse.obj b, hB ⟨e.counitIso.app b⟩⟩

/-- `ALGD-C0-EQUIV-19` (定理 19, p.13).
Every category has a skeleton: the full subcategory of chosen representatives of the isomorphism
classes. Any two skeletons `S, T ⊂ C` are isomorphic categories. -/
theorem skeleton_exists_unique :
    (∃ P : ObjectProperty C, IsSkeleton P) ∧
      ∀ {P Q : ObjectProperty C}, IsSkeleton P → IsSkeleton Q →
        Nonempty (IsoCat P.FullSubcategory Q.FullSubcategory) := by
  refine ⟨⟨fun c ↦ (⟦c⟧ : Quotient (isIsomorphicSetoid C)).out = c, ⟨?_, fun c ↦ ?_⟩⟩,
    fun {P Q} hP hQ ↦ ?_⟩
  · intro s t ⟨e⟩
    apply ObjectProperty.FullSubcategory.ext
    rw [← s.2, ← t.2]
    exact congrArg Quotient.out (Quotient.sound ⟨(ObjectProperty.ι _).mapIso e⟩)
  · refine ⟨⟨(⟦c⟧ : Quotient (isIsomorphicSetoid C)).out, by rw [Quotient.out_eq]⟩, ?_⟩
    exact Quotient.mk_out (s := isIsomorphicSetoid C) c
  · obtain ⟨eP⟩ := equivalence_of_isSkeleton hP
    obtain ⟨eQ⟩ := equivalence_of_isSkeleton hQ
    have := isIso_of_skeletal (eP.trans eQ.symm) hP.1 hQ.1
    exact ⟨(eP.trans eQ.symm).functor.asIsomorphism⟩

/-- `ALGD-C0-EQUIV-20` (定理 20, p.14).
For skeletons `S ⊂ C` and `T ⊂ D`, `C ≃ D` if and only if `S` and `T` are isomorphic
categories. -/
theorem equivalence_iff_skeleton_iso {P : ObjectProperty C} {Q : ObjectProperty D}
    (hP : IsSkeleton P) (hQ : IsSkeleton Q) :
    Nonempty (C ≌ D) ↔ Nonempty (IsoCat P.FullSubcategory Q.FullSubcategory) := by
  obtain ⟨eP⟩ := equivalence_of_isSkeleton hP
  obtain ⟨eQ⟩ := equivalence_of_isSkeleton hQ
  constructor
  · rintro ⟨e⟩
    have := isIso_of_skeletal ((eP.trans e).trans eQ.symm) hP.1 hQ.1
    exact ⟨((eP.trans e).trans eQ.symm).functor.asIsomorphism⟩
  · rintro ⟨i⟩
    exact ⟨(eP.symm.trans i.toEquivalence).trans eQ⟩

/-! ## Examples -/

section MSet

variable (M : Type u) [Monoid M]

/-- A left `M`-set `X`, regarded as a functor from the one-object category of `M` to `Set`:
`∗ ↦ X`, and `m` acts by left multiplication. -/
abbrev actionFunctor (X : Type u) [MulAction M X] : SingleObj M ⥤ Type u where
  obj _ := X
  map m := TypeCat.ofHom fun x ↦ (show M from m) • x
  map_id _ := by
    ext x
    exact one_smul M x
  map_comp f g := by
    ext x
    exact mul_smul (show M from g) (show M from f) x

/-- `ALGD-C0-EQUIV-01` (例 1, pp.2–3).
For left `M`-sets `X`, `Y` regarded as functors `F, G : M → Set`, a natural transformation
`θ : F ⇒ G` is a single map `θ_∗ : X → Y` with `θ_∗(m x) = m θ_∗(x)`, and every homomorphism of
left `M`-sets `X → Y` is `θ_∗` for exactly one `θ`. -/
theorem natTrans_iff_mulActionHom (X Y : Type u) [MulAction M X] [MulAction M Y] :
    (∀ (θ : actionFunctor M X ⟶ actionFunctor M Y) (m : M) (x : X),
      θ.app (SingleObj.star M) (m • x) = m • (θ.app (SingleObj.star M) x : Y)) ∧
      ∀ f : X →[M] Y, ∃! θ : actionFunctor M X ⟶ actionFunctor M Y,
        ∀ x, θ.app (SingleObj.star M) x = f x := by
  refine ⟨fun θ m x ↦ congrArg (fun φ : X ⟶ Y ↦ φ x)
    (θ.naturality (X := SingleObj.star M) (Y := SingleObj.star M) m), fun f ↦ ?_⟩
  refine ⟨{ app _ := TypeCat.ofHom f
            naturality _ _ m := by
              ext x
              exact f.map_smul (show M from m) x }, fun _ ↦ rfl, fun θ hθ ↦ ?_⟩
  ext ⟨⟩ x
  exact hθ x

end MSet

section FinVect

/-- `FinVect_ℝ`: finite-dimensional real vector spaces and linear maps. -/
abbrev FinVect := FGModuleCat.{0} ℝ

/-- Dualization `F : FinVect_ℝ^op → FinVect_ℝ`, `V ↦ V*`, `f ↦ (φ ↦ φ ∘ f)`. -/
noncomputable def dualFunctor : FinVectᵒᵖ ⥤ FinVect where
  obj V := FGModuleCat.of ℝ (Module.Dual ℝ V.unop)
  map f := FGModuleCat.ofHom f.unop.hom.hom.dualMap
  map_id _ := rfl
  map_comp _ _ := rfl

/-- The evaluation maps `θ_V : V → V**`, `θ_V(x)(φ) = φ(x)`, as a natural transformation
`id ⇒ F ∘ F^op`. -/
noncomputable def evalNatTrans : 𝟭 FinVect ⟶ dualFunctor.rightOp ⋙ dualFunctor where
  app V := FGModuleCat.ofHom (Module.Dual.eval ℝ V)
  naturality _ _ f := by
    ext x
    rfl

/-- `ALGD-C0-EQUIV-02` (例 2, pp.3–4).
In `FinVect_ℝ`, dualization is a functor `F : FinVect_ℝ^op → FinVect_ℝ`, and the maps
`θ_V : V → V**`, `θ_V(x)(φ) = φ(x)`, form a natural isomorphism `id ⇒ F ∘ F^op`: each `θ_V` is an
isomorphism, and `F F f ∘ θ_V = θ_W ∘ f`. mathlib's `Module.Dual.eval` is `θ_V`. -/
theorem evalNatTrans_isIso :
    (∀ V : FinVect, (evalNatTrans.app V).hom.hom = Module.Dual.eval ℝ V) ∧
      IsIso evalNatTrans := by
  refine ⟨fun _ ↦ rfl, (NatTrans.isIso_iff_isIso_app _).2 fun V ↦ ?_⟩
  exact (Module.evalEquiv ℝ V).toFGModuleCatIso.isIso_hom

end FinVect

section Matrix

/-- The category of matrices: objects are the natural numbers, morphisms `m → n` are the real
`n × m` matrices, and composition is the matrix product. -/
def MatCat : Type := ℕ

instance : Category.{0} MatCat where
  Hom m n := Matrix (Fin (show ℕ from n)) (Fin (show ℕ from m)) ℝ
  id _ := 1
  comp M N := N * M
  id_comp M := Matrix.mul_one M
  comp_id M := Matrix.one_mul M
  assoc M N K := (Matrix.mul_assoc K N M).symm

/-- The functor `C → FinVect_ℝ`, `n ↦ ℝⁿ`, sending a matrix to its linear map. -/
noncomputable def matFunctor : MatCat ⥤ FinVect where
  obj n := FGModuleCat.of ℝ (Fin (show ℕ from n) → ℝ)
  map M := FGModuleCat.ofHom (Matrix.toLin' M)
  map_id _ := FGModuleCat.hom_ext Matrix.toLin'_one
  map_comp M N := FGModuleCat.hom_ext (Matrix.toLin'_mul N M)

instance : matFunctor.Full :=
  ⟨fun {_ _} f ↦ ⟨LinearMap.toMatrix' f.hom.hom, FGModuleCat.hom_ext (Matrix.toLin'_toMatrix' _)⟩⟩

instance : matFunctor.Faithful :=
  ⟨fun {_ _} _ _ h ↦ Matrix.toLin'.injective (congrArg (fun f ↦ f.hom.hom) h)⟩

/-- Every finite-dimensional space `V` is isomorphic to `ℝⁿ` with `n = dim V`. -/
noncomputable def isoFinFun (V : FinVect) :
    matFunctor.obj (show MatCat from Module.finrank ℝ V) ≅ V :=
  ((Module.finBasis ℝ V).equivFun.toFGModuleCatIso).symm

instance : matFunctor.EssSurj :=
  ⟨fun V ↦ ⟨_, ⟨isoFinFun V⟩⟩⟩

/-- `ALGD-C0-EQUIV-13` (例 13, pp.10–11).
Let `C` have the natural numbers as objects and the real `n × m` matrices as morphisms `m → n`,
with the matrix product as composition. Then `F : C → FinVect_ℝ`, `n ↦ ℝⁿ`, sending a matrix to
its linear map, is fully faithful and essentially surjective, so `C ≃ FinVect_ℝ`. -/
theorem matFunctor_equivalence :
    matFunctor.Full ∧ matFunctor.Faithful ∧ matFunctor.EssSurj ∧ Nonempty (MatCat ≌ FinVect) :=
  ⟨inferInstance, inferInstance, inferInstance,
    ⟨haveI : matFunctor.IsEquivalence := {}; matFunctor.asEquivalence⟩⟩

/-- The spaces `ℝⁿ`, as a property of objects of `FinVect_ℝ`. -/
def standardSpaces : ObjectProperty FinVect :=
  fun V ↦ ∃ n : ℕ, V = FGModuleCat.of ℝ (Fin n → ℝ)

/-- The functor from the matrix category to the full subcategory of the spaces `ℝⁿ`. -/
noncomputable abbrev matToStandard : MatCat ⥤ standardSpaces.FullSubcategory :=
  standardSpaces.lift matFunctor fun n ↦ ⟨n, rfl⟩

lemma finrank_eq_of_iso {m n : ℕ}
    (e : FGModuleCat.of ℝ (Fin m → ℝ) ≅ FGModuleCat.of ℝ (Fin n → ℝ)) : m = n := by
  have := (FGModuleCat.isoToLinearEquiv e).finrank_eq
  simpa only [FGModuleCat.of_carrier, Module.finrank_fin_fun] using this

/-- `ALGD-C0-EQUIV-18` (例 18, p.13).
The full subcategory `S ⊂ FinVect_ℝ` with objects `{ℝⁿ | n ∈ ℕ}` is a skeleton of `FinVect_ℝ`,
and it is isomorphic to the matrix category `C` of 例 13. -/
theorem standardSpaces_skeleton :
    IsSkeleton standardSpaces ∧ matToStandard.IsIso := by
  refine ⟨⟨fun s t ⟨e⟩ ↦ ?_, fun V ↦ ⟨⟨_, Module.finrank ℝ V, rfl⟩, ⟨isoFinFun V⟩⟩⟩, ?_⟩
  · obtain ⟨s, m, hm⟩ := s
    obtain ⟨t, n, hn⟩ := t
    subst hm hn
    have : m = n := finrank_eq_of_iso (standardSpaces.ι.mapIso e)
    subst this
    rfl
  · refine { faithful := Functor.Faithful.of_comp_iso (standardSpaces.liftCompιIso matFunctor _)
             full := Functor.Full.of_comp_faithful_iso (standardSpaces.liftCompιIso matFunctor _)
             bijective_obj := ⟨fun m n h ↦ ?_, fun ⟨V, n, hn⟩ ↦ ⟨n, ?_⟩⟩ }
    · exact finrank_eq_of_iso (eqToIso (congrArg ObjectProperty.FullSubcategory.obj h))
    · exact ObjectProperty.FullSubcategory.ext hn.symm

end Matrix

/-- `ALGD-C0-EQUIV-10` (例 10, p.10).
For sets `X`, `Y` regarded as discrete categories, a map `F : X → Y` regarded as a functor is
faithful; it is full iff `F` is injective, essentially surjective iff `F` is surjective, and so it
gives an equivalence iff `F` is bijective. -/
theorem discrete_functor {X : Type u} {Y : Type v} (F : X → Y) :
    (Discrete.functor fun x ↦ Discrete.mk (F x)).Faithful ∧
      ((Discrete.functor fun x ↦ Discrete.mk (F x)).Full ↔ Function.Injective F) ∧
      ((Discrete.functor fun x ↦ Discrete.mk (F x)).EssSurj ↔ Function.Surjective F) ∧
      ((Discrete.functor fun x ↦ Discrete.mk (F x)).IsEquivalence ↔ Function.Bijective F) := by
  set G := Discrete.functor fun x ↦ Discrete.mk (F x)
  have hfaith : G.Faithful := ⟨fun {_ _} _ _ _ ↦ Subsingleton.elim _ _⟩
  have hfull : G.Full ↔ Function.Injective F := by
    constructor
    · intro _ a b h
      have g : G.obj ⟨a⟩ ⟶ G.obj ⟨b⟩ := eqToHom (by simp [G, h])
      exact Discrete.eq_of_hom (G.preimage g)
    · intro h
      exact ⟨fun {a b} g ↦ ⟨eqToHom (Discrete.ext (h (Discrete.eq_of_hom (X := G.obj a)
        (Y := G.obj b) g))), Subsingleton.elim _ _⟩⟩
  have hess : G.EssSurj ↔ Function.Surjective F := by
    constructor
    · intro _ y
      obtain ⟨⟨x⟩, ⟨e⟩⟩ := EssSurj.mem_essImage (F := G) ⟨y⟩
      exact ⟨x, Discrete.eq_of_hom (X := G.obj ⟨x⟩) (Y := ⟨y⟩) e.hom⟩
    · intro h
      refine ⟨fun ⟨y⟩ ↦ ?_⟩
      obtain ⟨x, rfl⟩ := h y
      exact ⟨⟨x⟩, ⟨Iso.refl _⟩⟩
  refine ⟨hfaith, hfull, hess, ⟨fun h ↦ ⟨hfull.1 h.full, hess.1 h.essSurj⟩, fun h ↦ ?_⟩⟩
  have := hfull.2 h.1
  have := hess.2 h.2
  exact {}

/-- `ALGD-C0-EQUIV-11` (例 11, p.10).
For groups `G`, `H` regarded as categories, a homomorphism `F : G → H` regarded as a functor is
essentially surjective; it is faithful iff `F` is injective and full iff `F` is surjective, so it
gives an equivalence iff `F` is bijective, that is, a group isomorphism. -/
theorem singleObj_functor {G : Type u} [Group G] {H : Type v} [Group H] (F : G →* H) :
    (SingleObj.mapHom G H F).EssSurj ∧
      ((SingleObj.mapHom G H F).Faithful ↔ Function.Injective F) ∧
      ((SingleObj.mapHom G H F).Full ↔ Function.Surjective F) ∧
      ((SingleObj.mapHom G H F).IsEquivalence ↔ Function.Bijective F) := by
  set Φ := SingleObj.mapHom G H F
  have hess : Φ.EssSurj := ⟨fun _ ↦ ⟨SingleObj.star G, ⟨Iso.refl _⟩⟩⟩
  have hfaith : Φ.Faithful ↔ Function.Injective F :=
    ⟨fun _ ↦ Φ.map_injective (X := SingleObj.star G) (Y := SingleObj.star G),
      fun h ↦ ⟨fun {_ _} _ _ e ↦ h e⟩⟩
  have hfull : Φ.Full ↔ Function.Surjective F :=
    ⟨fun _ ↦ Φ.map_surjective (X := SingleObj.star G) (Y := SingleObj.star G),
      fun h ↦ ⟨fun {_ _} g ↦ h g⟩⟩
  refine ⟨hess, hfaith, hfull, ⟨fun h ↦ ⟨hfaith.1 h.faithful, hfull.1 h.full⟩, fun h ↦ ?_⟩⟩
  have := hfaith.2 h.1
  have := hfull.2 h.2
  exact {}

section Preorder

variable (X : Type u) [Preorder X]

/-- The canonical surjection `π : X → X/∼` as a functor. -/
abbrev quotientFunctor : X ⥤ Antisymmetrization X (· ≤ ·) :=
  (toAntisymmetrization_mono (α := X)).functor

/-- `ALGD-C0-EQUIV-12` (例 12, p.10).
For a preorder `X`, let `a ∼ b` iff `a ≤ b` and `b ≤ a`, and order `X/∼` by `[a] ≤ [b]` iff
`a ≤ b`; this is a partial order (mathlib's `Antisymmetrization`). The canonical surjection
`π : X → X/∼` is a fully faithful, essentially surjective functor, so `X ≃ X/∼`: every preorder is
equivalent to a partial order. -/
theorem preorder_equivalence :
    (∀ a b : X, toAntisymmetrization (· ≤ ·) a ≤ toAntisymmetrization (· ≤ ·) b ↔ a ≤ b) ∧
      (quotientFunctor X).Full ∧ (quotientFunctor X).Faithful ∧ (quotientFunctor X).EssSurj ∧
      Nonempty (X ≌ Antisymmetrization X (· ≤ ·)) := by
  have hfull : (quotientFunctor X).Full :=
    ⟨fun {a b} g ↦ ⟨homOfLE (toAntisymmetrization_le_toAntisymmetrization_iff.1 g.le),
      Subsingleton.elim _ _⟩⟩
  have hfaith : (quotientFunctor X).Faithful := ⟨fun {_ _} _ _ _ ↦ Subsingleton.elim _ _⟩
  have hess : (quotientFunctor X).EssSurj := ⟨fun q ↦ ⟨ofAntisymmetrization _ q,
    ⟨eqToIso (toAntisymmetrization_ofAntisymmetrization _ q)⟩⟩⟩
  have : (quotientFunctor X).IsEquivalence := {}
  exact ⟨fun _ _ ↦ toAntisymmetrization_le_toAntisymmetrization_iff, hfull, hfaith, hess,
    ⟨(quotientFunctor X).asEquivalence⟩⟩

/-- `ALGD-C0-EQUIV-17` (例 17, p.13).
A partially ordered set regarded as a category is skeletal. Hence a preorder `X` has a skeleton:
the full subcategory of chosen representatives of the classes of `∼`, and it is isomorphic to
`X/∼`. -/
theorem preorder_skeleton :
    (∀ (Y : Type u) [PartialOrder Y], Skeletal Y) ∧
      ∃ P : ObjectProperty X, IsSkeleton P ∧
        Nonempty (IsoCat P.FullSubcategory (Antisymmetrization X (· ≤ ·))) := by
  refine ⟨fun Y _ a b ⟨e⟩ ↦ le_antisymm e.hom.le e.inv.le, ?_⟩
  let P : ObjectProperty X := fun x ↦
    ofAntisymmetrization (· ≤ ·) (toAntisymmetrization (· ≤ ·) x) = x
  have hrep : ∀ q : Antisymmetrization X (· ≤ ·), P (ofAntisymmetrization _ q) := fun q ↦ by
    simp only [P, toAntisymmetrization_ofAntisymmetrization]
  have hinj : ∀ s t : P.FullSubcategory, toAntisymmetrization (· ≤ ·) s.obj =
      toAntisymmetrization (· ≤ ·) t.obj → s = t := fun s t h ↦
    ObjectProperty.FullSubcategory.ext (by rw [← s.2, ← t.2, h])
  have hskel : IsSkeleton P := by
    refine ⟨fun s t ⟨e⟩ ↦ hinj s t ?_, fun c ↦ ⟨⟨_, hrep (toAntisymmetrization _ c)⟩, ?_⟩⟩
    · exact le_antisymm
        (toAntisymmetrization_le_toAntisymmetrization_iff.2 ((P.ι.mapIso e).hom.le))
        (toAntisymmetrization_le_toAntisymmetrization_iff.2 ((P.ι.mapIso e).inv.le))
    · have h := toAntisymmetrization_ofAntisymmetrization (· ≤ ·) (toAntisymmetrization _ c)
      exact ⟨⟨homOfLE (toAntisymmetrization_le_toAntisymmetrization_iff.1 h.le),
        homOfLE (toAntisymmetrization_le_toAntisymmetrization_iff.1 h.ge),
        Subsingleton.elim _ _, Subsingleton.elim _ _⟩⟩
  let Φ : P.FullSubcategory ⥤ Antisymmetrization X (· ≤ ·) := P.ι ⋙ quotientFunctor X
  have : Φ.IsIso :=
    { faithful := ⟨fun {_ _} _ _ _ ↦ ObjectProperty.hom_ext _ (Subsingleton.elim _ _)⟩
      full := ⟨fun {s t} g ↦ ⟨ObjectProperty.homMk
        (homOfLE (toAntisymmetrization_le_toAntisymmetrization_iff.1 g.le)),
        Subsingleton.elim _ _⟩⟩
      bijective_obj := ⟨fun s t h ↦ hinj s t h, fun q ↦ ⟨⟨_, hrep q⟩,
        toAntisymmetrization_ofAntisymmetrization _ q⟩⟩ }
  exact ⟨P, hskel, ⟨Φ.asIsomorphism⟩⟩

end Preorder

/-! ## Axiom audit

Each verified declaration must depend only on Lean's standard axioms. The expected
output is pinned with `#guard_msgs`, so `lake build` fails if it changes. -/

/-- info: 'ProjectEpisteme.AlgD.CatEquivalence.natTrans_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms natTrans_iff

/-- info: 'ProjectEpisteme.AlgD.CatEquivalence.natIso_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms natIso_iff

/-- info: 'ProjectEpisteme.AlgD.CatEquivalence.equivalence_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms equivalence_iff

/-- info: 'ProjectEpisteme.AlgD.CatEquivalence.functor_properties' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms functor_properties

/-- info: 'ProjectEpisteme.AlgD.CatEquivalence.forget_grp_conservative_not_essInjective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms forget_grp_conservative_not_essInjective

/-- info: 'ProjectEpisteme.AlgD.CatEquivalence.conservative_of_fullyFaithful' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms conservative_of_fullyFaithful

/-- info: 'ProjectEpisteme.AlgD.CatEquivalence.essInjective_of_full_conservative' depends on axioms: [propext, Classical.choice] -/
#guard_msgs (whitespace := lax) in #print axioms essInjective_of_full_conservative

/-- info: 'ProjectEpisteme.AlgD.CatEquivalence.essInjective_of_fullyFaithful' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms essInjective_of_fullyFaithful

/-- info: 'ProjectEpisteme.AlgD.CatEquivalence.comp_properties' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms comp_properties

/-- info: 'ProjectEpisteme.AlgD.CatEquivalence.givesEquivalence_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms givesEquivalence_iff

/-- info: 'ProjectEpisteme.AlgD.CatEquivalence.equivalence_trans' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms equivalence_trans

/-- info: 'ProjectEpisteme.AlgD.CatEquivalence.isoCat_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms isoCat_iff

/-- info: 'ProjectEpisteme.AlgD.CatEquivalence.properties_of_natIso' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms properties_of_natIso

/-- info: 'ProjectEpisteme.AlgD.CatEquivalence.inclusion_functor' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms inclusion_functor

/-- info: 'ProjectEpisteme.AlgD.CatEquivalence.inclusion_faithful_full_iff' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms inclusion_faithful_full_iff

/-- info: 'ProjectEpisteme.AlgD.CatEquivalence.isEquivalence_ι' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms isEquivalence_ι

/-- info: 'ProjectEpisteme.AlgD.CatEquivalence.skeletal_iff' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms skeletal_iff

/-- info: 'ProjectEpisteme.AlgD.CatEquivalence.IsSkeleton' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms IsSkeleton

/-- info: 'ProjectEpisteme.AlgD.CatEquivalence.equivalence_of_isSkeleton' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms equivalence_of_isSkeleton

/-- info: 'ProjectEpisteme.AlgD.CatEquivalence.skeleton_exists_unique' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms skeleton_exists_unique

/-- info: 'ProjectEpisteme.AlgD.CatEquivalence.equivalence_iff_skeleton_iso' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms equivalence_iff_skeleton_iso

/-- info: 'ProjectEpisteme.AlgD.CatEquivalence.natTrans_iff_mulActionHom' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms natTrans_iff_mulActionHom

/-- info: 'ProjectEpisteme.AlgD.CatEquivalence.evalNatTrans_isIso' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms evalNatTrans_isIso

/-- info: 'ProjectEpisteme.AlgD.CatEquivalence.matFunctor_equivalence' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms matFunctor_equivalence

/-- info: 'ProjectEpisteme.AlgD.CatEquivalence.standardSpaces_skeleton' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms standardSpaces_skeleton

/-- info: 'ProjectEpisteme.AlgD.CatEquivalence.discrete_functor' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms discrete_functor

/-- info: 'ProjectEpisteme.AlgD.CatEquivalence.singleObj_functor' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms singleObj_functor

/-- info: 'ProjectEpisteme.AlgD.CatEquivalence.preorder_equivalence' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms preorder_equivalence

/-- info: 'ProjectEpisteme.AlgD.CatEquivalence.preorder_skeleton' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms preorder_skeleton

/-- info: 'ProjectEpisteme.AlgD.CatEquivalence.isIso_of_skeletal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms isIso_of_skeletal

/-- info: 'ProjectEpisteme.AlgD.CatEquivalence.finrank_eq_of_iso' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms finrank_eq_of_iso

end ProjectEpisteme.AlgD.CatEquivalence
