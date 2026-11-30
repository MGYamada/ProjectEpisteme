/-
Copyright (c) 2026 Masahiko G. Yamada. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Algebra.Category.Grp.Adjunctions
public import Mathlib.Algebra.Category.Grp.Basic
public import Mathlib.Algebra.Category.Grp.Limits
public import Mathlib.CategoryTheory.Adjunction.Limits
public import Mathlib.CategoryTheory.Functor.OfSequence
public import Mathlib.CategoryTheory.Limits.Constructions.Pullbacks
public import Mathlib.CategoryTheory.Limits.Preorder
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.BinaryProducts
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Basic
public import Mathlib.CategoryTheory.Limits.Types.Products
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Topology.Category.TopCat.Adjunctions
public import Mathlib.Topology.Category.TopCat.Limits.Basic
public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Topology.Order.MonotoneConvergence

/-!
# alg-d, Chapter 0: 普遍性 (Universality)

Source: alg-d, 「全ての概念はKan拡張である」, Chapter 0, `universality.pdf`
(<https://alg-d.com/math/kan_extension/universality.pdf>), printed date 2026-04-20,
SHA-256 `b8f17b83d325b59ed39837013be30902da08413d7b4fe08850b1053a3dd062f3`,
retrieved 2026-11-26. Ledger: `docs/ledger/algd/C0-UNIV.md`.

## Conventions

* The source defines products, terminal objects, pullbacks and equalizers by universal
  properties of the form "there is a unique `h` making the diagram commute". These are stated
  here as the propositions `IsProduct`, `IsTerminalObj`, `IsPullbackOf`, `IsEqualizerOf` and
  `IsProductFamily`, and each is shown equivalent to mathlib's `IsLimit` (or the Prop-valued
  `IsPullback`) for the corresponding cone.
* The source writes `q₀ = p₀ ∘ h`; mathlib writes `q₀ = h ≫ p₀`.
* For a pullback of `f : a → c` and `g : b → c`, the source's `⟨u, p₀ : u → a, p₁ : u → b⟩` is
  mathlib's `IsPullback p₀ p₁ f g`. A commutative square with top `t`, left `l`, right `r` and
  bottom `s` is a pullback in the source's sense when `⟨·, l, t⟩` is a pullback of `s` and `r`.
* `Set`, `Grp`, `Ab` and `Top` are `Type u`, `GrpCat.{u}`, `AddCommGrpCat.{u}` and `TopCat.{u}`.
* Posets are regarded as categories through `Preorder.smallCategory`.
-/

@[expose] public section

namespace ProjectEpisteme.AlgD.Universality

open CategoryTheory Limits Opposite Filter Topology

universe w v u

variable {C : Type u} [Category.{v} C]

/-! ## Products -/

/-- `ALGD-C0-UNIV-D01` (定義 (直積), p.1).
`⟨u, p₀, p₁⟩` is a product of `a` and `b`: for every `v` with `q₀ : v → a` and `q₁ : v → b`
there is a unique `h : v → u` with `q₀ = p₀ ∘ h` and `q₁ = p₁ ∘ h`. -/
def IsProduct {a b u : C} (p₀ : u ⟶ a) (p₁ : u ⟶ b) : Prop :=
  ∀ (v : C) (q₀ : v ⟶ a) (q₁ : v ⟶ b), ∃! h : v ⟶ u, q₀ = h ≫ p₀ ∧ q₁ = h ≫ p₁

/-- The source's product is mathlib's limit binary fan. -/
theorem isProduct_iff {a b u : C} (p₀ : u ⟶ a) (p₁ : u ⟶ b) :
    IsProduct p₀ p₁ ↔ Nonempty (IsLimit (BinaryFan.mk p₀ p₁)) := by
  constructor
  · intro h
    choose l hl huniq using h
    exact ⟨BinaryFan.isLimitMk (fun s ↦ l s.pt s.fst s.snd) (fun s ↦ (hl _ _ _).1.symm)
      (fun s ↦ (hl _ _ _).2.symm) (fun s m h₀ h₁ ↦ huniq _ _ _ m ⟨h₀.symm, h₁.symm⟩)⟩
  · rintro ⟨hl⟩ v q₀ q₁
    obtain ⟨l, hl₀, hl₁⟩ := BinaryFan.IsLimit.lift' hl q₀ q₁
    exact ⟨l, ⟨hl₀.symm, hl₁.symm⟩, fun m ⟨h₀, h₁⟩ ↦ BinaryFan.IsLimit.hom_ext hl
      (by simp only [BinaryFan.mk_fst] at hl₀ ⊢; rw [hl₀, h₀])
      (by simp only [BinaryFan.mk_snd] at hl₁ ⊢; rw [hl₁, h₁])⟩

/-- `ALGD-C0-UNIV-01` (例 1, p.2).
In `Set`, the product set `X × Y` with the projections is a product of `X` and `Y`: for
`q₀ : Z → X` and `q₁ : Z → Y`, the map `h(a) = ⟨q₀(a), q₁(a)⟩` is the unique `h` with
`q₀ = p₀ ∘ h` and `q₁ = p₁ ∘ h`. -/
theorem types_isProduct (X Y : Type u) :
    IsProduct (TypeCat.ofHom (Prod.fst : X × Y → X)) (TypeCat.ofHom Prod.snd) ∧
      ∀ (Z : Type u) (q₀ : Z ⟶ X) (q₁ : Z ⟶ Y) (h : Z ⟶ X × Y),
        (q₀ = h ≫ TypeCat.ofHom Prod.fst ∧ q₁ = h ≫ TypeCat.ofHom Prod.snd) ↔
          h = TypeCat.ofHom fun a ↦ (q₀ a, q₁ a) := by
  have key : ∀ (Z : Type u) (q₀ : Z ⟶ X) (q₁ : Z ⟶ Y) (h : Z ⟶ X × Y),
      (q₀ = h ≫ TypeCat.ofHom Prod.fst ∧ q₁ = h ≫ TypeCat.ofHom Prod.snd) ↔
        h = TypeCat.ofHom fun a ↦ (q₀ a, q₁ a) := by
    intro Z q₀ q₁ h
    constructor
    · rintro ⟨rfl, rfl⟩
      rfl
    · rintro rfl
      exact ⟨rfl, rfl⟩
  exact ⟨fun Z q₀ q₁ ↦ ⟨_, (key Z q₀ q₁ _).2 rfl, fun h hh ↦ (key Z q₀ q₁ h).1 hh⟩, key⟩

/-- `ALGD-C0-UNIV-02` (例 2, p.2).
In `Grp`, the direct product group `G × H` with the projections is a product of `G` and `H`. -/
theorem grp_isProduct (G H : GrpCat.{u}) :
    IsProduct (u := GrpCat.of (G × H)) (GrpCat.ofHom (MonoidHom.fst G H))
      (GrpCat.ofHom (MonoidHom.snd G H)) := by
  intro K q₀ q₁
  refine ⟨GrpCat.ofHom (q₀.hom.prod q₁.hom), ⟨rfl, rfl⟩, fun h ⟨h₀, h₁⟩ ↦ ?_⟩
  ext x
  · exact congrArg (fun φ : K ⟶ G ↦ φ x) h₀.symm
  · exact congrArg (fun φ : K ⟶ H ↦ φ x) h₁.symm

/-- `ALGD-C0-UNIV-03` (例 3, p.2).
In `Top`, the product space `X × Y` (product topology) with the projections is a product of
`X` and `Y`. -/
theorem top_isProduct (X Y : TopCat.{u}) :
    IsProduct (u := TopCat.of (X × Y)) (TopCat.ofHom ⟨Prod.fst, continuous_fst⟩)
      (TopCat.ofHom ⟨Prod.snd, continuous_snd⟩) := by
  intro Z q₀ q₁
  refine ⟨TopCat.ofHom ⟨fun z ↦ (q₀ z, q₁ z), q₀.hom.continuous.prodMk q₁.hom.continuous⟩,
    ⟨rfl, rfl⟩, fun h ⟨h₀, h₁⟩ ↦ ?_⟩
  ext z
  · exact congrArg (fun φ : Z ⟶ X ↦ φ z) h₀.symm
  · exact congrArg (fun φ : Z ⟶ Y ↦ φ z) h₁.symm

section Poset

variable {X : Type u} [PartialOrder X]

/-- In a poset, a product of `a` and `b` is an infimum of `{a, b}`. -/
theorem isProduct_iff_isGLB {a b u : X} (p₀ : u ⟶ a) (p₁ : u ⟶ b) :
    IsProduct p₀ p₁ ↔ IsGLB {a, b} u := by
  constructor
  · intro h
    refine ⟨?_, fun v hv ↦ ?_⟩
    · rintro x (rfl | rfl)
      exacts [p₀.le, p₁.le]
    · obtain ⟨k, -, -⟩ := h v (homOfLE (hv (by simp))) (homOfLE (hv (by simp)))
      exact k.le
  · intro h v q₀ q₁
    have hv : v ∈ lowerBounds {a, b} := by
      rintro x (rfl | rfl)
      exacts [q₀.le, q₁.le]
    exact ⟨homOfLE (h.2 hv), ⟨Subsingleton.elim _ _, Subsingleton.elim _ _⟩,
      fun _ _ ↦ Subsingleton.elim _ _⟩

/-- `ALGD-C0-UNIV-04` (例 4, p.2).
In a poset regarded as a category, `⟨u, p₀, p₁⟩` is a product of `a` and `b` exactly when
`u ≤ a`, `u ≤ b`, and every `v` with `v ≤ a` and `v ≤ b` satisfies `v ≤ u`, that is, when `u`
is the infimum of `{a, b}`. Products need not exist (in the nonempty subsets of `ℕ`, `{0}` and
`{1}` have none), and in a total order `min a b` is a product of `a` and `b`. -/
theorem poset_isProduct (a b u : X) :
    ((∃ (p₀ : u ⟶ a) (p₁ : u ⟶ b), IsProduct p₀ p₁) ↔
        u ≤ a ∧ u ≤ b ∧ ∀ v, v ≤ a → v ≤ b → v ≤ u) ∧
      ((∃ (p₀ : u ⟶ a) (p₁ : u ⟶ b), IsProduct p₀ p₁) ↔ IsGLB {a, b} u) := by
  have h₂ : ((∃ (p₀ : u ⟶ a) (p₁ : u ⟶ b), IsProduct p₀ p₁) ↔ IsGLB {a, b} u) := by
    constructor
    · rintro ⟨p₀, p₁, h⟩
      exact (isProduct_iff_isGLB p₀ p₁).1 h
    · intro h
      exact ⟨homOfLE (h.1 (by simp)), homOfLE (h.1 (by simp)),
        (isProduct_iff_isGLB _ _).2 h⟩
  refine ⟨h₂.trans ⟨fun h ↦ ⟨h.1 (by simp), h.1 (by simp), fun v hva hvb ↦ h.2 ?_⟩,
    fun ⟨hua, hub, h⟩ ↦ ⟨?_, fun v hv ↦ h v (hv (by simp)) (hv (by simp))⟩⟩, h₂⟩
  · rintro x (rfl | rfl)
    exacts [hva, hvb]
  · rintro x (rfl | rfl)
    exacts [hua, hub]

/-- The nonempty subsets of `ℕ`, ordered by inclusion. -/
abbrev NonemptySets := {s : Set ℕ // s.Nonempty}

/-- Products need not exist in a poset: `{0}` and `{1}` have no common lower bound among the
nonempty subsets of `ℕ`. -/
theorem poset_isProduct_not_exists :
    ¬ ∃ (u : NonemptySets) (p₀ : u ⟶ ⟨{0}, by simp⟩) (p₁ : u ⟶ ⟨{1}, by simp⟩),
      IsProduct p₀ p₁ := by
  rintro ⟨⟨u, x, hx⟩, p₀, p₁, -⟩
  have h₀ : x ∈ ({0} : Set ℕ) := p₀.le hx
  have h₁ : x ∈ ({1} : Set ℕ) := p₁.le hx
  simp only [Set.mem_singleton_iff] at h₀ h₁
  omega

/-- In a total order, `min a b` is a product of `a` and `b`. -/
theorem linearOrder_isProduct_min {Y : Type u} [LinearOrder Y] (a b : Y) :
    IsProduct (homOfLE (min_le_left a b)) (homOfLE (min_le_right a b)) :=
  (isProduct_iff_isGLB _ _).2 (by simpa using isGLB_pair (a := a) (b := b))

end Poset

/-- `ALGD-C0-UNIV-05` (例 5, p.3).
In the power set `P(X)`, ordered by inclusion, the product of `Y` and `Z` is `Y ∩ Z`; so `P(X)`
has all binary products. -/
theorem powerset_isProduct {X : Type u} (Y Z : Set X) :
    IsProduct (homOfLE (Set.inter_subset_left : Y ∩ Z ⊆ Y))
      (homOfLE (Set.inter_subset_right : Y ∩ Z ⊆ Z)) :=
  (isProduct_iff_isGLB _ _).2 (by simpa using isGLB_pair (a := Y) (b := Z))

/-- `ALGD-C0-UNIV-06` (命題 6, p.3).
If `⟨u, p₀, p₁⟩` and `⟨v, q₀, q₁⟩` are products of `a` and `b`, then `u ≅ v`: the morphisms
`h : v → u` and `k : u → v` given by the two universal properties satisfy `h ∘ k = id_u` and
`k ∘ h = id_v`. -/
theorem nonempty_iso_of_isProduct {a b u v : C} {p₀ : u ⟶ a} {p₁ : u ⟶ b} {q₀ : v ⟶ a}
    {q₁ : v ⟶ b} (hp : IsProduct p₀ p₁) (hq : IsProduct q₀ q₁) : Nonempty (u ≅ v) := by
  obtain ⟨h, ⟨h₀, h₁⟩, -⟩ := hp v q₀ q₁
  obtain ⟨k, ⟨k₀, k₁⟩, -⟩ := hq u p₀ p₁
  refine ⟨⟨k, h, ?_, ?_⟩⟩
  · obtain ⟨_, -, huniq⟩ := hp u p₀ p₁
    rw [huniq (k ≫ h) ⟨by rw [Category.assoc, ← h₀, ← k₀], by rw [Category.assoc, ← h₁, ← k₁]⟩,
      huniq (𝟙 u) ⟨(Category.id_comp _).symm, (Category.id_comp _).symm⟩]
  · obtain ⟨_, -, huniq⟩ := hq v q₀ q₁
    rw [huniq (h ≫ k) ⟨by rw [Category.assoc, ← k₀, ← h₀], by rw [Category.assoc, ← k₁, ← h₁]⟩,
      huniq (𝟙 v) ⟨(Category.id_comp _).symm, (Category.id_comp _).symm⟩]

/-- `ALGD-C0-UNIV-D02` (prose after 命題 6, p.4).
When `a` and `b` have a product, one of them is chosen and written `a × b`: mathlib's
`Limits.prod a b` with `prod.fst` and `prod.snd`, chosen by `HasBinaryProduct a b`, which
holds exactly when some product exists. By 命題 6 any other product is isomorphic to it. -/
theorem chosen_product (a b : C) :
    ((∃ (u : C) (p₀ : u ⟶ a) (p₁ : u ⟶ b), IsProduct p₀ p₁) ↔ HasBinaryProduct a b) ∧
      ∀ [HasBinaryProduct a b], IsProduct (prod.fst : a ⨯ b ⟶ a) prod.snd := by
  have hprod : ∀ [HasBinaryProduct a b], IsProduct (prod.fst : a ⨯ b ⟶ a) prod.snd := by
    intro _
    exact (isProduct_iff _ _).2 ⟨(prodIsProd a b).ofIsoLimit (Iso.refl _)⟩
  refine ⟨⟨?_, fun _ ↦ ⟨_, _, _, hprod⟩⟩, hprod⟩
  rintro ⟨u, p₀, p₁, h⟩
  exact ⟨⟨⟨_, ((isProduct_iff p₀ p₁).1 h).some⟩⟩⟩

/-! ## Terminal objects, pullbacks and equalizers -/

/-- `ALGD-C0-UNIV-D03` (定義 (終対象), p.4).
`u` is a terminal object: for every `v` there is exactly one morphism `v → u` (written `!`). -/
def IsTerminalObj (u : C) : Prop :=
  ∀ v : C, ∃! _ : v ⟶ u, True

/-- The source's terminal object is mathlib's `IsTerminal`. -/
theorem isTerminalObj_iff (u : C) : IsTerminalObj u ↔ Nonempty (IsTerminal u) := by
  constructor
  · intro h
    choose l _ huniq using h
    exact ⟨IsTerminal.ofUniqueHom l fun v m ↦ huniq v m trivial⟩
  · rintro ⟨t⟩ v
    exact ⟨t.from v, trivial, fun _ _ ↦ t.hom_ext _ _⟩

/-- `ALGD-C0-UNIV-D04` (定義 (pullback), p.5).
`⟨u, p₀, p₁⟩` is a pullback of `f : a → c` and `g : b → c` (written `a ×_c b`):
`f ∘ p₀ = g ∘ p₁`, and for every `⟨v, q₀, q₁⟩` with `f ∘ q₀ = g ∘ q₁` there is a unique
`h : v → u` with `q₀ = p₀ ∘ h` and `q₁ = p₁ ∘ h`. -/
def IsPullbackOf {a b c u : C} (f : a ⟶ c) (g : b ⟶ c) (p₀ : u ⟶ a) (p₁ : u ⟶ b) : Prop :=
  p₀ ≫ f = p₁ ≫ g ∧ ∀ (v : C) (q₀ : v ⟶ a) (q₁ : v ⟶ b), q₀ ≫ f = q₁ ≫ g →
    ∃! h : v ⟶ u, q₀ = h ≫ p₀ ∧ q₁ = h ≫ p₁

/-- The source's pullback is mathlib's `IsPullback`, with the same order of arguments. -/
theorem isPullbackOf_iff {a b c u : C} (f : a ⟶ c) (g : b ⟶ c) (p₀ : u ⟶ a) (p₁ : u ⟶ b) :
    IsPullbackOf f g p₀ p₁ ↔ IsPullback p₀ p₁ f g := by
  constructor
  · rintro ⟨w, h⟩
    choose l hl huniq using fun s : PullbackCone f g ↦ h s.pt s.fst s.snd s.condition
    exact IsPullback.of_isLimit (c := PullbackCone.mk p₀ p₁ w) (PullbackCone.IsLimit.mk w l
      (fun s ↦ (hl s).1.symm) (fun s ↦ (hl s).2.symm)
      (fun s m h₀ h₁ ↦ huniq s m ⟨h₀.symm, h₁.symm⟩))
  · intro h
    refine ⟨h.w, fun v q₀ q₁ w ↦ ⟨h.lift q₀ q₁ w, ⟨(h.lift_fst _ _ _).symm,
      (h.lift_snd _ _ _).symm⟩, fun m ⟨h₀, h₁⟩ ↦ h.hom_ext ?_ ?_⟩⟩
    · rw [h.lift_fst, h₀]
    · rw [h.lift_snd, h₁]

/-- `ALGD-C0-UNIV-D05` (定義 (equalizer), p.6).
`⟨u, e⟩` is an equalizer of `f, g : a → b`: `f ∘ e = g ∘ e`, and for every `⟨v, e'⟩` with
`f ∘ e' = g ∘ e'` there is a unique `h : v → u` with `e' = e ∘ h`. -/
def IsEqualizerOf {a b u : C} (f g : a ⟶ b) (e : u ⟶ a) : Prop :=
  e ≫ f = e ≫ g ∧ ∀ (v : C) (e' : v ⟶ a), e' ≫ f = e' ≫ g → ∃! h : v ⟶ u, e' = h ≫ e

/-- The source's equalizer is mathlib's limit fork. -/
theorem isEqualizerOf_iff {a b u : C} (f g : a ⟶ b) (e : u ⟶ a) :
    IsEqualizerOf f g e ↔ ∃ w : e ≫ f = e ≫ g, Nonempty (IsLimit (Fork.ofι e w)) := by
  constructor
  · rintro ⟨w, h⟩
    choose l hl huniq using fun s : Fork f g ↦ h s.pt s.ι s.condition
    exact ⟨w, ⟨Fork.IsLimit.mk _ l (fun s ↦ (hl s).symm) (fun s m hm ↦ huniq s m hm.symm)⟩⟩
  · rintro ⟨w, ⟨hl⟩⟩
    refine ⟨w, fun v e' w' ↦ ?_⟩
    obtain ⟨l, hl', huniq⟩ := Fork.IsLimit.existsUnique hl e' w'
    exact ⟨l, hl'.symm, fun m hm ↦ huniq m hm.symm⟩

/-- `ALGD-C0-UNIV-R01` (prose after 定義 (equalizer), p.6).
Terminal objects, pullbacks and equalizers are unique up to isomorphism when they exist. -/
theorem unique_up_to_iso :
    (∀ {u u' : C}, IsTerminalObj u → IsTerminalObj u' → Nonempty (u ≅ u')) ∧
      (∀ {a b c u u' : C} {f : a ⟶ c} {g : b ⟶ c} {p₀ : u ⟶ a} {p₁ : u ⟶ b} {p₀' : u' ⟶ a}
        {p₁' : u' ⟶ b}, IsPullbackOf f g p₀ p₁ → IsPullbackOf f g p₀' p₁' → Nonempty (u ≅ u')) ∧
      ∀ {a b u u' : C} {f g : a ⟶ b} {e : u ⟶ a} {e' : u' ⟶ a},
        IsEqualizerOf f g e → IsEqualizerOf f g e' → Nonempty (u ≅ u') := by
  refine ⟨fun h h' ↦ ?_, fun h h' ↦ ?_, fun h h' ↦ ?_⟩
  · obtain ⟨t⟩ := (isTerminalObj_iff _).1 h
    obtain ⟨t'⟩ := (isTerminalObj_iff _).1 h'
    exact ⟨t.uniqueUpToIso t'⟩
  · exact ⟨((isPullbackOf_iff _ _ _ _).1 h).isoIsPullback _ _ ((isPullbackOf_iff _ _ _ _).1 h')⟩
  · obtain ⟨w, ⟨l⟩⟩ := (isEqualizerOf_iff _ _ _).1 h
    obtain ⟨w', ⟨l'⟩⟩ := (isEqualizerOf_iff _ _ _).1 h'
    exact ⟨l.conePointUniqueUpToIso l'⟩

/-- `ALGD-C0-UNIV-07` (例 7, p.6).
In `Set`: a one-point set `1` is a terminal object; for `f : X → Z` and `g : Y → Z`,
`X ×_Z Y = {⟨a, b⟩ ∈ X × Y | f(a) = g(b)}` with the projections is a pullback; for
`f, g : X → Y`, `U = {a ∈ X | f(a) = g(a)}` with the inclusion is an equalizer. -/
theorem types_examples :
    IsTerminalObj (PUnit.{u + 1} : Type u) ∧
      (∀ {X Y Z : Type u} (f : X ⟶ Z) (g : Y ⟶ Z),
        IsPullbackOf f g (TypeCat.ofHom fun p : {p : X × Y // f p.1 = g p.2} ↦ p.1.1)
          (TypeCat.ofHom fun p : {p : X × Y // f p.1 = g p.2} ↦ p.1.2)) ∧
      ∀ {X Y : Type u} (f g : X ⟶ Y),
        IsEqualizerOf f g (TypeCat.ofHom fun a : {a : X // f a = g a} ↦ a.1) := by
  refine ⟨fun v ↦ ⟨TypeCat.ofHom fun _ ↦ PUnit.unit, trivial, fun _ _ ↦ rfl⟩,
    fun f g ↦ ⟨?_, fun v q₀ q₁ w ↦ ?_⟩, fun f g ↦ ⟨?_, fun v e w ↦ ?_⟩⟩
  · ext p
    exact p.2
  · refine ⟨TypeCat.ofHom fun x ↦ ⟨(q₀ x, q₁ x), congrArg (fun φ : v ⟶ _ ↦ φ x) w⟩,
      ⟨rfl, rfl⟩, fun h ⟨h₀, h₁⟩ ↦ ?_⟩
    ext x
    · exact congrArg (fun φ : v ⟶ _ ↦ φ x) h₀.symm
    · exact congrArg (fun φ : v ⟶ _ ↦ φ x) h₁.symm
  · ext a
    exact a.2
  · refine ⟨TypeCat.ofHom fun x ↦ ⟨e x, congrArg (fun φ : v ⟶ _ ↦ φ x) w⟩, rfl,
      fun h hh ↦ ?_⟩
    ext x
    exact congrArg (fun φ : v ⟶ _ ↦ φ x) hh.symm

/-- `ALGD-C0-UNIV-08` (例 8, p.7).
In `Ab`, the trivial group is a terminal object, and for `f : A → B` the kernel `ker(f)` with
its inclusion `i` is an equalizer of `f` and the zero map `0 : A → B`. -/
theorem ab_examples :
    IsTerminalObj (AddCommGrpCat.of PUnit.{u + 1}) ∧
      ∀ {A B : AddCommGrpCat.{u}} (f : A ⟶ B),
        IsEqualizerOf f 0 (AddCommGrpCat.ofHom f.hom.ker.subtype) := by
  refine ⟨fun v ↦ ⟨0, trivial, fun _ _ ↦ by ext⟩, fun f ↦ ⟨?_, fun v e w ↦ ?_⟩⟩
  · ext ⟨x, hx⟩
    exact hx
  · have he : ∀ x, e x ∈ f.hom.ker := fun x ↦ congrArg (fun φ : v ⟶ _ ↦ φ x) w
    refine ⟨AddCommGrpCat.ofHom (e.hom.codRestrict _ he), rfl, fun h hh ↦ ?_⟩
    ext x
    exact congrArg (fun φ : v ⟶ _ ↦ φ x) hh.symm

/-- `ALGD-C0-UNIV-09` (命題 9, p.7).
In a commutative diagram with top row `a →f b →g c`, bottom row `x →f' y →g' z` and vertical maps
`α : a → x`, `β : b → y`, `γ : c → z`, suppose the right square is a pullback. Then the left
square is a pullback if and only if the outer rectangle is. -/
theorem pullback_pasting {a b c x y z : C} {f : a ⟶ b} {g : b ⟶ c} {f' : x ⟶ y} {g' : y ⟶ z}
    {α : a ⟶ x} {β : b ⟶ y} {γ : c ⟶ z} (hl : f ≫ β = α ≫ f')
    (hr : IsPullbackOf g' γ β g) :
    IsPullbackOf f' β α f ↔ IsPullbackOf (f' ≫ g') γ α (f ≫ g) := by
  rw [isPullbackOf_iff, isPullbackOf_iff] at *
  exact ⟨fun h ↦ ((IsPullback.paste_horiz_iff hr.flip hl).2 h.flip).flip,
    fun h ↦ ((IsPullback.paste_horiz_iff hr.flip hl).1 h.flip).flip⟩

/-- `ALGD-C0-UNIV-D06` (定義 (直積・pullback・equalizer を持つ), p.10).
`C` has (binary) products, pullbacks or equalizers when every pair of objects, every cospan
`a → c ← b`, or every parallel pair `f, g : a → b` has one. These are mathlib's
`HasBinaryProducts`, `HasPullbacks` and `HasEqualizers`. -/
theorem has_iff :
    ((∀ a b : C, ∃ (u : C) (p₀ : u ⟶ a) (p₁ : u ⟶ b), IsProduct p₀ p₁) ↔ HasBinaryProducts C) ∧
      ((∀ {a b c : C} (f : a ⟶ c) (g : b ⟶ c), ∃ (u : C) (p₀ : u ⟶ a) (p₁ : u ⟶ b),
        IsPullbackOf f g p₀ p₁) ↔ HasPullbacks C) ∧
      ((∀ {a b : C} (f g : a ⟶ b), ∃ (u : C) (e : u ⟶ a), IsEqualizerOf f g e) ↔
        HasEqualizers C) := by
  refine ⟨⟨fun h ↦ ?_, fun _ a b ↦ (chosen_product a b).1.2 inferInstance⟩, ⟨fun h ↦ ?_,
    fun _ a b c f g ↦ ⟨_, _, _, (isPullbackOf_iff _ _ _ _).2 (IsPullback.of_hasPullback f g)⟩⟩,
    ⟨fun h ↦ ?_, fun _ a b f g ↦ ⟨_, equalizer.ι f g, (isEqualizerOf_iff _ _ _).2
      ⟨equalizer.condition f g, ⟨(equalizerIsEqualizer f g).ofIsoLimit (Iso.refl _)⟩⟩⟩⟩⟩
  · exact @hasBinaryProducts_of_hasLimit_pair C _ (fun {a b} ↦ (chosen_product a b).1.1 (h a b))
  · refine @hasPullbacks_of_hasLimit_cospan C _ fun {a b c f g} ↦ ?_
    obtain ⟨u, p₀, p₁, hp⟩ := h f g
    exact ((isPullbackOf_iff _ _ _ _).1 hp).hasPullback
  · refine @hasEqualizers_of_hasLimit_parallelPair C _ fun {a b f g} ↦ ?_
    obtain ⟨u, e, he⟩ := h f g
    obtain ⟨w, ⟨l⟩⟩ := (isEqualizerOf_iff _ _ _).1 he
    exact ⟨⟨⟨_, l⟩⟩⟩

/-- `ALGD-C0-UNIV-10` (命題 10, p.10).
If `⟨a × b, p₀, p₁⟩` is a product and `⟨u, e⟩` is an equalizer of `f ∘ p₀, g ∘ p₁ : a × b → c`,
then `⟨u, p₀ ∘ e, p₁ ∘ e⟩` is a pullback of `f : a → c` and `g : b → c`. Hence a category with
products and equalizers has pullbacks. -/
theorem isPullbackOf_of_isEqualizerOf {a b c ab u : C} {f : a ⟶ c} {g : b ⟶ c} {p₀ : ab ⟶ a}
    {p₁ : ab ⟶ b} {e : u ⟶ ab} (hp : IsProduct p₀ p₁) (he : IsEqualizerOf (p₀ ≫ f) (p₁ ≫ g) e) :
    IsPullbackOf f g (e ≫ p₀) (e ≫ p₁) ∧
      (HasBinaryProducts C → HasEqualizers C → HasPullbacks C) := by
  refine ⟨⟨by simpa only [Category.assoc] using he.1, fun v q₀ q₁ w ↦ ?_⟩,
    fun _ _ ↦ hasPullbacks_of_hasBinaryProducts_of_hasEqualizers C⟩
  obtain ⟨h, ⟨h₀, h₁⟩, -⟩ := hp v q₀ q₁
  obtain ⟨k, hk, -⟩ := he.2 v h (by rw [← Category.assoc, ← Category.assoc, ← h₀, ← h₁, w])
  refine ⟨k, ⟨by rw [← Category.assoc, ← hk, h₀], by rw [← Category.assoc, ← hk, h₁]⟩,
    fun k' ⟨k₀, k₁⟩ ↦ ?_⟩
  obtain ⟨_, -, huniq⟩ := hp v q₀ q₁
  have hk' : k' ≫ e = h := (huniq (k' ≫ e) ⟨by rw [Category.assoc]; exact k₀,
    by rw [Category.assoc]; exact k₁⟩).trans (huniq h ⟨h₀, h₁⟩).symm
  obtain ⟨_, -, kuniq⟩ := he.2 v h (by rw [← Category.assoc, ← Category.assoc, ← h₀, ← h₁, w])
  rw [kuniq k' hk'.symm, kuniq k hk]

/-- `ALGD-C0-UNIV-11` (命題 11, p.12).
If `C` has products and `a ∈ C`, the object map `b ↦ b × a` extends to a functor `F : C → C`:
for `f : b → c`, `F f : b × a → c × a` is the unique morphism with `p₀ ∘ F f = f ∘ p₀` and
`p₁ ∘ F f = p₁`. In mathlib this is `prod.functor.flip.obj a`, with `F f = prod.map f (𝟙 a)`. -/
theorem prod_right_functor [HasBinaryProducts C] (a : C) :
    (∀ b : C, (prod.functor.flip.obj a).obj b = (b ⨯ a)) ∧
      ∀ {b c : C} (f : b ⟶ c) (m : b ⨯ a ⟶ c ⨯ a),
        (m ≫ prod.fst = prod.fst ≫ f ∧ m ≫ prod.snd = prod.snd) ↔
          m = (prod.functor.flip.obj a).map f := by
  refine ⟨fun _ ↦ rfl, fun f m ↦ ⟨fun ⟨h₀, h₁⟩ ↦ ?_, ?_⟩⟩
  · apply prod.hom_ext
    · simpa using h₀
    · simpa using h₁
  · rintro rfl
    simp

/-- `ALGD-C0-UNIV-12` (例 12, p.13).
For a family `{a_j}_{j ∈ J}`, `⟨∏ a_j, {p_j}⟩` is a product: for every `⟨v, {q_j}⟩` there is a
unique `h : v → ∏ a_j` with `q_i = p_i ∘ h` for all `i`. This is mathlib's limit fan, with no
bound on the size of `J`. The binary product is the case `J = {0, 1}`, and in `Set`, `Grp` and
`Top` the usual product with the projections is a product. -/
def IsProductFamily {J : Type w} {a : J → C} {P : C} (p : ∀ j, P ⟶ a j) : Prop :=
  ∀ (v : C) (q : ∀ j, v ⟶ a j), ∃! h : v ⟶ P, ∀ i, q i = h ≫ p i

/-- The source's product of a family is mathlib's limit fan. -/
theorem isProductFamily_iff {J : Type w} {a : J → C} {P : C} (p : ∀ j, P ⟶ a j) :
    IsProductFamily p ↔ Nonempty (IsLimit (Fan.mk P p)) := by
  constructor
  · intro h
    choose l hl huniq using fun s : Fan a ↦ h s.pt s.proj
    exact ⟨Fan.IsLimit.mk _ l (fun s j ↦ (hl s j).symm)
      (fun s m hm ↦ huniq s m fun j ↦ (hm j).symm)⟩
  · rintro ⟨hl⟩ v q
    refine ⟨Fan.IsLimit.lift hl q, fun i ↦ (Fan.IsLimit.fac hl q i).symm, fun m hm ↦
      Fan.IsLimit.hom_ext hl _ _ fun i ↦ ?_⟩
    rw [Fan.IsLimit.fac]
    exact (hm i).symm

/-- The binary product is the product of the family indexed by `{0, 1}`. -/
theorem isProductFamily_fin_two_iff {a b u : C} (p₀ : u ⟶ a) (p₁ : u ⟶ b) :
    IsProductFamily (a := ![a, b]) (Fin.cases p₀ (Fin.cases p₁ fun i ↦ i.elim0)) ↔
      IsProduct p₀ p₁ := by
  constructor
  · intro h v q₀ q₁
    obtain ⟨k, hk, huniq⟩ := h v (Fin.cases q₀ (Fin.cases q₁ fun i ↦ i.elim0))
    exact ⟨k, ⟨hk 0, hk 1⟩, fun m ⟨h₀, h₁⟩ ↦ huniq m (Fin.cases h₀ (Fin.cases h₁ fun i ↦ i.elim0))⟩
  · intro h v q
    obtain ⟨k, ⟨h₀, h₁⟩, huniq⟩ := h v (q 0) (q 1)
    refine ⟨k, Fin.cases h₀ (Fin.cases h₁ fun i ↦ i.elim0), fun m hm ↦ huniq m ⟨hm 0, hm 1⟩⟩

/-- In `Set`, `Grp` and `Top`, the usual product with the projections is a product. -/
theorem product_family_examples {J : Type u} :
    (∀ (X : J → Type u), IsProductFamily (a := X) (P := ∀ j, X j)
      fun j ↦ TypeCat.ofHom fun x ↦ x j) ∧
    (∀ (G : J → GrpCat.{u}), IsProductFamily (a := G) (P := GrpCat.of (∀ j, G j))
      fun j ↦ GrpCat.ofHom (Pi.evalMonoidHom (fun j ↦ G j) j)) ∧
    ∀ (X : J → TopCat.{u}), IsProductFamily (a := X) (P := TopCat.of (∀ j, X j))
      fun j ↦ TopCat.ofHom ⟨fun x ↦ x j, continuous_apply j⟩ := by
  refine ⟨fun X v q ↦ ⟨TypeCat.ofHom fun x j ↦ q j x, fun _ ↦ rfl, fun h hh ↦ ?_⟩,
    fun G v q ↦ ⟨GrpCat.ofHom (MonoidHom.pi fun j ↦ (q j).hom), fun _ ↦ rfl, fun h hh ↦ ?_⟩,
    fun X v q ↦ ⟨TopCat.ofHom ⟨fun x j ↦ q j x, continuous_pi fun j ↦ (q j).hom.continuous⟩,
      fun _ ↦ rfl, fun h hh ↦ ?_⟩⟩
  · ext x j
    exact (congrArg (fun φ : v ⟶ _ ↦ φ x) (hh j)).symm
  · ext x j
    exact (congrArg (fun φ : v ⟶ _ ↦ φ x) (hh j)).symm
  · ext x j
    exact (congrArg (fun φ : v ⟶ _ ↦ φ x) (hh j)).symm

/-- `ALGD-C0-UNIV-13` (例 13, p.14).
For a decreasing sequence `x₀ ≥ x₁ ≥ ⋯` of reals, regard `x₀ ← x₁ ← ⋯` as a diagram in the poset
`ℝ`. A real `l` is the vertex of a limit cone of this diagram exactly when it is the infimum of
the sequence, and this holds exactly when `xₙ → l`. In particular, if the sequence is not bounded
below, neither the categorical nor the analytic limit exists. -/
theorem real_sequence_limit (x : ℕ → ℝ) (hx : Antitone x) (l : ℝ) :
    ((∃ c : Cone (Functor.ofOpSequence fun n ↦ homOfLE (hx (Nat.le_succ n))),
        c.pt = l ∧ Nonempty (IsLimit c)) ↔ IsGLB (Set.range x) l) ∧
      (IsGLB (Set.range x) l ↔ Tendsto x atTop (𝓝 l)) := by
  have hrange : Set.range (Functor.ofOpSequence fun n ↦ homOfLE (hx (Nat.le_succ n))).obj =
      Set.range x := by
    ext y
    exact ⟨fun ⟨n, hn⟩ ↦ ⟨n.unop, hn⟩, fun ⟨n, hn⟩ ↦ ⟨op n, hn⟩⟩
  refine ⟨⟨fun ⟨c, hc, ⟨hl⟩⟩ ↦ ?_, fun h ↦ ?_⟩,
    ⟨tendsto_atTop_isGLB hx, isGLB_of_tendsto_atTop hx⟩⟩
  · rw [← hc, ← hrange]
    exact Preorder.isGLB_of_isLimit _ hl
  · rw [← hrange] at h
    exact ⟨(Preorder.limitConeOfIsGLB _ h).cone, rfl, ⟨(Preorder.limitConeOfIsGLB _ h).isLimit⟩⟩

section Padic

variable (p : ℕ)

/-- The reduction map `ℤ/p^{n+2} → ℤ/p^{n+1}`. -/
def reduction (n : ℕ) : ZMod (p ^ (n + 1 + 1)) → ZMod (p ^ (n + 1)) :=
  ZMod.castHom (pow_dvd_pow p (Nat.le_succ (n + 1))) _

/-- The tower `ℤ/pℤ ← ℤ/p²ℤ ← ℤ/p³ℤ ← ⋯` in `Set`; the object at `n` is `ℤ/p^{n+1}ℤ`. -/
abbrev tower : ℕᵒᵖ ⥤ Type :=
  Functor.ofOpSequence (X := fun n ↦ ZMod (p ^ (n + 1))) fun n ↦ TypeCat.ofHom (reduction p n)

/-- The compatible sequences `⟨x_n mod p^n⟩` in `∏ ℤ/p^nℤ`. -/
abbrev Compatible : Type :=
  {x : ∀ n : ℕ, ZMod (p ^ (n + 1)) // ∀ n, reduction p n (x (n + 1)) = x n}

/-- The cone of compatible sequences with the projections. -/
def compatibleCone : Cone (tower p) where
  pt := Compatible p
  π := NatTrans.ofOpSequence (fun n ↦ TypeCat.ofHom fun x : Compatible p ↦ x.1 n) fun n ↦ by
    simp only [Functor.const_obj_map, Functor.ofOpSequence_map_homOfLE_succ]
    ext x
    exact (x.2 n).symm

/-- `ALGD-C0-UNIV-14` (例 14, pp.14–16).
For a prime `p`, let `ℤ_p` be a limit in `Set` of `ℤ/pℤ ← ℤ/p²ℤ ← ⋯` (reduction maps). Then the
induced map `ℤ_p → ∏ ℤ/p^nℤ` is injective, and the set of compatible sequences
`{⟨x_n⟩ ∈ ∏ ℤ/p^nℤ | x_{n+1} ≡ x_n mod p^n}` with the projections is a limit, so the limit
exists. The objects are indexed from `0`, with `ℤ/p^{n+1}ℤ` at `n`. -/
theorem padic_limit [Fact p.Prime] :
    (∀ (c : Cone (tower p)), IsLimit c →
      Function.Injective fun (x : c.pt) (n : ℕ) ↦ c.π.app (op n) x) ∧
      Nonempty (IsLimit (compatibleCone p)) := by
  refine ⟨fun c hc x y hxy ↦ ?_, ⟨?_⟩⟩
  · have key : (TypeCat.ofHom fun _ : PUnit.{1} ↦ x) = TypeCat.ofHom fun _ : PUnit.{1} ↦ y :=
      hc.hom_ext fun j ↦ by
        ext
        exact congrFun hxy j.unop
    exact congrArg (fun φ : PUnit.{1} ⟶ c.pt ↦ φ PUnit.unit) key
  · refine
      { lift s := TypeCat.ofHom fun v ↦ ⟨fun n ↦ s.π.app (op n) v, fun n ↦ ?_⟩
        fac s j := rfl
        uniq s m hm := ?_ }
    · have h := s.π.naturality (homOfLE (Nat.le_add_right n 1)).op
      simp only [Functor.const_obj_map, Functor.ofOpSequence_map_homOfLE_succ] at h
      exact (congrArg (fun φ : s.pt ⟶ _ ↦ φ v) h).symm
    · ext v
      exact Subtype.ext (funext fun n ↦ congrArg (fun φ : s.pt ⟶ _ ↦ φ v) (hm (op n)))

end Padic

/-- `ALGD-C0-UNIV-R02` (closing remarks, pp.16–17).
The forgetful functors from `Grp`, `Ab` and `Top` to `Set` preserve binary products,
`U(G × H) ≅ U(G) × U(H)` by the canonical comparison map, because each is a right adjoint
(to the free group, the free abelian group and the discrete space functor). -/
theorem forget_preserves_products :
    (∀ G H : GrpCat.{u}, IsIso (prodComparison (forget GrpCat.{u}) G H)) ∧
      (∀ A B : AddCommGrpCat.{u}, IsIso (prodComparison (forget AddCommGrpCat.{u}) A B)) ∧
      ∀ X Y : TopCat.{u}, IsIso (prodComparison (forget TopCat.{u}) X Y) := by
  have := GrpCat.adj.{u}.rightAdjoint_preservesLimits.{0, 0}
  have := AddCommGrpCat.adj.{u}.rightAdjoint_preservesLimits.{0, 0}
  have := TopCat.adj₁.{u}.rightAdjoint_preservesLimits.{0, 0}
  exact ⟨fun _ _ ↦ inferInstance, fun _ _ ↦ inferInstance, fun _ _ ↦ inferInstance⟩

/-! ## Axiom audit

Each verified declaration must depend only on Lean's standard axioms. The expected
output is pinned with `#guard_msgs`, so `lake build` fails if it changes. -/

/-- info: 'ProjectEpisteme.AlgD.Universality.IsProduct' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms IsProduct

/-- info: 'ProjectEpisteme.AlgD.Universality.types_isProduct' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms types_isProduct

/-- info: 'ProjectEpisteme.AlgD.Universality.grp_isProduct' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms grp_isProduct

/-- info: 'ProjectEpisteme.AlgD.Universality.top_isProduct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms top_isProduct

/-- info: 'ProjectEpisteme.AlgD.Universality.poset_isProduct' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms poset_isProduct

/-- info: 'ProjectEpisteme.AlgD.Universality.powerset_isProduct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms powerset_isProduct

/-- info: 'ProjectEpisteme.AlgD.Universality.nonempty_iso_of_isProduct' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms nonempty_iso_of_isProduct

/-- info: 'ProjectEpisteme.AlgD.Universality.chosen_product' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms chosen_product

/-- info: 'ProjectEpisteme.AlgD.Universality.IsTerminalObj' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms IsTerminalObj

/-- info: 'ProjectEpisteme.AlgD.Universality.IsPullbackOf' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms IsPullbackOf

/-- info: 'ProjectEpisteme.AlgD.Universality.IsEqualizerOf' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms IsEqualizerOf

/-- info: 'ProjectEpisteme.AlgD.Universality.unique_up_to_iso' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms unique_up_to_iso

/-- info: 'ProjectEpisteme.AlgD.Universality.types_examples' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms types_examples

/-- info: 'ProjectEpisteme.AlgD.Universality.ab_examples' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms ab_examples

/-- info: 'ProjectEpisteme.AlgD.Universality.pullback_pasting' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms pullback_pasting

/-- info: 'ProjectEpisteme.AlgD.Universality.has_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms has_iff

/-- info: 'ProjectEpisteme.AlgD.Universality.isPullbackOf_of_isEqualizerOf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms isPullbackOf_of_isEqualizerOf

/-- info: 'ProjectEpisteme.AlgD.Universality.prod_right_functor' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms prod_right_functor

/-- info: 'ProjectEpisteme.AlgD.Universality.IsProductFamily' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms IsProductFamily

/-- info: 'ProjectEpisteme.AlgD.Universality.real_sequence_limit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms real_sequence_limit

/-- info: 'ProjectEpisteme.AlgD.Universality.padic_limit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms padic_limit

/-- info: 'ProjectEpisteme.AlgD.Universality.forget_preserves_products' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms forget_preserves_products

/-- info: 'ProjectEpisteme.AlgD.Universality.isProduct_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms isProduct_iff

/-- info: 'ProjectEpisteme.AlgD.Universality.isTerminalObj_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms isTerminalObj_iff

/-- info: 'ProjectEpisteme.AlgD.Universality.isPullbackOf_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms isPullbackOf_iff

/-- info: 'ProjectEpisteme.AlgD.Universality.isEqualizerOf_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms isEqualizerOf_iff

/-- info: 'ProjectEpisteme.AlgD.Universality.isProductFamily_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms isProductFamily_iff

/-- info: 'ProjectEpisteme.AlgD.Universality.isProductFamily_fin_two_iff' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms isProductFamily_fin_two_iff

/-- info: 'ProjectEpisteme.AlgD.Universality.product_family_examples' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms product_family_examples

/-- info: 'ProjectEpisteme.AlgD.Universality.poset_isProduct_not_exists' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms poset_isProduct_not_exists

/-- info: 'ProjectEpisteme.AlgD.Universality.linearOrder_isProduct_min' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms linearOrder_isProduct_min

end ProjectEpisteme.AlgD.Universality
