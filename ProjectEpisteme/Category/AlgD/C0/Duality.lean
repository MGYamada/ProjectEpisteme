/-
Copyright (c) 2026 Masahiko G. Yamada. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Algebra.Category.Grp.Basic
public import Mathlib.Algebra.Category.Ring.Instances
public import Mathlib.CategoryTheory.ConcreteCategory.EpiMono
public import Mathlib.CategoryTheory.Limits.Constructions.Pullbacks
public import Mathlib.CategoryTheory.Limits.EpiMono
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Basic
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.Mono
public import Mathlib.GroupTheory.Coprod.Basic
public import Mathlib.GroupTheory.PushoutI
public import Mathlib.RingTheory.Localization.FractionRing
public import Mathlib.Topology.Category.TopCat.Basic
public import Mathlib.Topology.Constructions.SumProd

/-!
# alg-d, Chapter 0: 双対 (Duality)

Source: alg-d, 「全ての概念はKan拡張である」, Chapter 0, `dual.pdf`
(<https://alg-d.com/math/kan_extension/dual.pdf>), printed date 2026-05-12,
SHA-256 `36de3e4f62c7a1c6e03fa1e998d74adaf89286cc4de349685219a34939100be5`,
retrieved 2026-11-26. Ledger: `docs/ledger/algd/C0-DUAL.md`.

## Conventions

* As in 「普遍性」, the source's universal properties are stated as propositions:
  `IsCoproduct`, `IsInitialObj`, `IsPushoutOf` and `IsCoequalizerOf`, each shown equivalent
  to mathlib's `IsColimit` (or the Prop-valued `IsPushout`). Source-layer modules do not import
  each other, so pullbacks and equalizers in §2 are mathlib's `IsPullback` and limit forks,
  which 「普遍性」 shows equivalent to the source's definitions.
* The source writes `q₀ = h ∘ p₀`; mathlib writes `q₀ = p₀ ≫ h`.
* For a pushout of `f : c → a` and `g : c → b`, the source's `⟨u, p₀ : a → u, p₁ : b → u⟩` is
  mathlib's `IsPushout f g p₀ p₁`. A commutative square with top `t`, left `l`, right `r` and
  bottom `s` is a pushout in the source's sense when `⟨·, s, r⟩` is a pushout of `l` and `t`.
* `Set`, `Grp`, `Ab`, `Top` and `CRing` are `Type u`, `GrpCat.{u}`, `AddCommGrpCat.{u}`,
  `TopCat.{u}` and `CommRingCat`. Monomorphisms and epimorphisms are mathlib's `Mono` and
  `Epi`.
-/

@[expose] public section

namespace ProjectEpisteme.AlgD.Duality

open CategoryTheory Limits Opposite

universe v u

variable {C : Type u} [Category.{v} C]

/-! ## 1. Colimits -/

/-- `ALGD-C0-DUAL-D01` (定義 (余直積), p.2).
`⟨u, p₀, p₁⟩` is a coproduct of `a` and `b`: for every `v` with `q₀ : a → v` and `q₁ : b → v`
there is a unique `h : u → v` with `q₀ = h ∘ p₀` and `q₁ = h ∘ p₁`. -/
def IsCoproduct {a b u : C} (p₀ : a ⟶ u) (p₁ : b ⟶ u) : Prop :=
  ∀ (v : C) (q₀ : a ⟶ v) (q₁ : b ⟶ v), ∃! h : u ⟶ v, q₀ = p₀ ≫ h ∧ q₁ = p₁ ≫ h

/-- The source's coproduct is mathlib's colimit binary cofan. -/
theorem isCoproduct_iff {a b u : C} (p₀ : a ⟶ u) (p₁ : b ⟶ u) :
    IsCoproduct p₀ p₁ ↔ Nonempty (IsColimit (BinaryCofan.mk p₀ p₁)) := by
  constructor
  · intro h
    choose l hl huniq using h
    exact ⟨BinaryCofan.isColimitMk (fun s ↦ l s.pt s.inl s.inr) (fun s ↦ (hl _ _ _).1.symm)
      (fun s ↦ (hl _ _ _).2.symm) (fun s m h₀ h₁ ↦ huniq _ _ _ m ⟨h₀.symm, h₁.symm⟩)⟩
  · rintro ⟨hl⟩ v q₀ q₁
    obtain ⟨l, hl₀, hl₁⟩ := BinaryCofan.IsColimit.desc' hl q₀ q₁
    exact ⟨l, ⟨hl₀.symm, hl₁.symm⟩, fun m ⟨h₀, h₁⟩ ↦ BinaryCofan.IsColimit.hom_ext hl
      (by simp only [BinaryCofan.mk_inl] at hl₀ ⊢; rw [hl₀, h₀])
      (by simp only [BinaryCofan.mk_inr] at hl₁ ⊢; rw [hl₁, h₁])⟩

/-- `ALGD-C0-DUAL-D02` (定義 (始対象), p.2).
`u` is an initial object (written `0`): for every `v` there is exactly one morphism `u → v`. -/
def IsInitialObj (u : C) : Prop :=
  ∀ v : C, ∃! _ : u ⟶ v, True

/-- The source's initial object is mathlib's `IsInitial`. -/
theorem isInitialObj_iff (u : C) : IsInitialObj u ↔ Nonempty (IsInitial u) := by
  constructor
  · intro h
    choose l _ huniq using h
    exact ⟨IsInitial.ofUniqueHom l fun v m ↦ huniq v m trivial⟩
  · rintro ⟨t⟩ v
    exact ⟨t.to v, trivial, fun _ _ ↦ t.hom_ext _ _⟩

/-- `ALGD-C0-DUAL-D03` (定義 (pushout), p.3).
`⟨u, p₀, p₁⟩` is a pushout of `f : c → a` and `g : c → b` (written `a ⨿_c b`):
`p₀ ∘ f = p₁ ∘ g`, and for every `⟨v, q₀, q₁⟩` with `q₀ ∘ f = q₁ ∘ g` there is a unique
`h : u → v` with `q₀ = h ∘ p₀` and `q₁ = h ∘ p₁`. -/
def IsPushoutOf {a b c u : C} (f : c ⟶ a) (g : c ⟶ b) (p₀ : a ⟶ u) (p₁ : b ⟶ u) : Prop :=
  f ≫ p₀ = g ≫ p₁ ∧ ∀ (v : C) (q₀ : a ⟶ v) (q₁ : b ⟶ v), f ≫ q₀ = g ≫ q₁ →
    ∃! h : u ⟶ v, q₀ = p₀ ≫ h ∧ q₁ = p₁ ≫ h

/-- The source's pushout is mathlib's `IsPushout`, with the same order of arguments. -/
theorem isPushoutOf_iff {a b c u : C} (f : c ⟶ a) (g : c ⟶ b) (p₀ : a ⟶ u) (p₁ : b ⟶ u) :
    IsPushoutOf f g p₀ p₁ ↔ IsPushout f g p₀ p₁ := by
  constructor
  · rintro ⟨w, h⟩
    choose l hl huniq using fun s : PushoutCocone f g ↦ h s.pt s.inl s.inr s.condition
    exact IsPushout.of_isColimit (c := PushoutCocone.mk p₀ p₁ w) (PushoutCocone.IsColimit.mk w l
      (fun s ↦ (hl s).1.symm) (fun s ↦ (hl s).2.symm)
      (fun s m h₀ h₁ ↦ huniq s m ⟨h₀.symm, h₁.symm⟩))
  · intro h
    refine ⟨h.w, fun v q₀ q₁ w ↦ ⟨h.desc q₀ q₁ w, ⟨(h.inl_desc _ _ _).symm,
      (h.inr_desc _ _ _).symm⟩, fun m ⟨h₀, h₁⟩ ↦ h.hom_ext ?_ ?_⟩⟩
    · rw [h.inl_desc, h₀]
    · rw [h.inr_desc, h₁]

/-- `ALGD-C0-DUAL-D04` (定義 (coequalizer), p.3).
`⟨u, e⟩` is a coequalizer of `f, g : a → b`: `e ∘ f = e ∘ g`, and for every `⟨v, e'⟩` with
`e' ∘ f = e' ∘ g` there is a unique `h : u → v` with `e' = h ∘ e`. -/
def IsCoequalizerOf {a b u : C} (f g : a ⟶ b) (e : b ⟶ u) : Prop :=
  f ≫ e = g ≫ e ∧ ∀ (v : C) (e' : b ⟶ v), f ≫ e' = g ≫ e' → ∃! h : u ⟶ v, e' = e ≫ h

/-- The source's coequalizer is mathlib's colimit cofork. -/
theorem isCoequalizerOf_iff {a b u : C} (f g : a ⟶ b) (e : b ⟶ u) :
    IsCoequalizerOf f g e ↔ ∃ w : f ≫ e = g ≫ e, Nonempty (IsColimit (Cofork.ofπ e w)) := by
  constructor
  · rintro ⟨w, h⟩
    choose l hl huniq using fun s : Cofork f g ↦ h s.pt s.π s.condition
    exact ⟨w, ⟨Cofork.IsColimit.mk _ l (fun s ↦ (hl s).symm)
      (fun s m hm ↦ huniq s m hm.symm)⟩⟩
  · rintro ⟨w, ⟨hl⟩⟩
    refine ⟨w, fun v e' w' ↦ ?_⟩
    obtain ⟨l, hl', huniq⟩ := Cofork.IsColimit.existsUnique hl e' w'
    exact ⟨l, hl'.symm, fun m hm ↦ huniq m hm.symm⟩

/-- `ALGD-C0-DUAL-R01` (prose after 定義 (余直積), p.2).
A coproduct of `a` and `b` in `C` is exactly a product of `a` and `b` in `C^op`, and likewise an
initial object, a pushout and a coequalizer in `C` are a terminal object, a pullback and an
equalizer in `C^op`. The right-hand sides are the definitions of 「普遍性」 written out in
`C^op`. -/
theorem dual_iff :
    (∀ {a b u : C} (p₀ : a ⟶ u) (p₁ : b ⟶ u), IsCoproduct p₀ p₁ ↔
      ∀ (v : Cᵒᵖ) (q₀ : v ⟶ op a) (q₁ : v ⟶ op b),
        ∃! h : v ⟶ op u, q₀ = h ≫ p₀.op ∧ q₁ = h ≫ p₁.op) ∧
    (∀ u : C, IsInitialObj u ↔ ∀ v : Cᵒᵖ, ∃! _ : v ⟶ op u, True) ∧
    (∀ {a b c u : C} (f : c ⟶ a) (g : c ⟶ b) (p₀ : a ⟶ u) (p₁ : b ⟶ u),
      IsPushoutOf f g p₀ p₁ ↔ p₀.op ≫ f.op = p₁.op ≫ g.op ∧
        ∀ (v : Cᵒᵖ) (q₀ : v ⟶ op a) (q₁ : v ⟶ op b), q₀ ≫ f.op = q₁ ≫ g.op →
          ∃! h : v ⟶ op u, q₀ = h ≫ p₀.op ∧ q₁ = h ≫ p₁.op) ∧
    ∀ {a b u : C} (f g : a ⟶ b) (e : b ⟶ u), IsCoequalizerOf f g e ↔
      e.op ≫ f.op = e.op ≫ g.op ∧ ∀ (v : Cᵒᵖ) (e' : v ⟶ op b), e' ≫ f.op = e' ≫ g.op →
        ∃! h : v ⟶ op u, e' = h ≫ e.op := by
  refine ⟨fun p₀ p₁ ↦ ⟨fun H v q₀ q₁ ↦ ?_, fun H v q₀ q₁ ↦ ?_⟩, fun u ↦ ⟨fun H v ↦ ?_, fun H v ↦ ?_⟩,
    fun f g p₀ p₁ ↦ ⟨fun ⟨w, H⟩ ↦ ⟨congrArg Quiver.Hom.op w, fun v q₀ q₁ wv ↦ ?_⟩,
      fun ⟨w, H⟩ ↦ ⟨Quiver.Hom.op_inj w, fun v q₀ q₁ wv ↦ ?_⟩⟩,
    fun f g e ↦ ⟨fun ⟨w, H⟩ ↦ ⟨congrArg Quiver.Hom.op w, fun v e' wv ↦ ?_⟩,
      fun ⟨w, H⟩ ↦ ⟨Quiver.Hom.op_inj w, fun v e' wv ↦ ?_⟩⟩⟩
  · obtain ⟨h, ⟨h₀, h₁⟩, hu⟩ := H v.unop q₀.unop q₁.unop
    exact ⟨h.op, ⟨Quiver.Hom.unop_inj h₀, Quiver.Hom.unop_inj h₁⟩, fun k ⟨k₀, k₁⟩ ↦
      Quiver.Hom.unop_inj (hu k.unop ⟨congrArg Quiver.Hom.unop k₀, congrArg Quiver.Hom.unop k₁⟩)⟩
  · obtain ⟨h, ⟨h₀, h₁⟩, hu⟩ := H (op v) q₀.op q₁.op
    exact ⟨h.unop, ⟨Quiver.Hom.op_inj h₀, Quiver.Hom.op_inj h₁⟩, fun k ⟨k₀, k₁⟩ ↦
      Quiver.Hom.op_inj (hu k.op ⟨congrArg Quiver.Hom.op k₀, congrArg Quiver.Hom.op k₁⟩)⟩
  · obtain ⟨h, -, hu⟩ := H v.unop
    exact ⟨h.op, trivial, fun k _ ↦ Quiver.Hom.unop_inj (hu k.unop trivial)⟩
  · obtain ⟨h, -, hu⟩ := H (op v)
    exact ⟨h.unop, trivial, fun k _ ↦ Quiver.Hom.op_inj (hu k.op trivial)⟩
  · obtain ⟨h, ⟨h₀, h₁⟩, hu⟩ := H v.unop q₀.unop q₁.unop (congrArg Quiver.Hom.unop wv)
    exact ⟨h.op, ⟨Quiver.Hom.unop_inj h₀, Quiver.Hom.unop_inj h₁⟩, fun k ⟨k₀, k₁⟩ ↦
      Quiver.Hom.unop_inj (hu k.unop ⟨congrArg Quiver.Hom.unop k₀, congrArg Quiver.Hom.unop k₁⟩)⟩
  · obtain ⟨h, ⟨h₀, h₁⟩, hu⟩ := H (op v) q₀.op q₁.op (congrArg Quiver.Hom.op wv)
    exact ⟨h.unop, ⟨Quiver.Hom.op_inj h₀, Quiver.Hom.op_inj h₁⟩, fun k ⟨k₀, k₁⟩ ↦
      Quiver.Hom.op_inj (hu k.op ⟨congrArg Quiver.Hom.op k₀, congrArg Quiver.Hom.op k₁⟩)⟩
  · obtain ⟨h, h₀, hu⟩ := H v.unop e'.unop (congrArg Quiver.Hom.unop wv)
    exact ⟨h.op, Quiver.Hom.unop_inj h₀, fun k k₀ ↦
      Quiver.Hom.unop_inj (hu k.unop (congrArg Quiver.Hom.unop k₀))⟩
  · obtain ⟨h, h₀, hu⟩ := H (op v) e'.op (congrArg Quiver.Hom.op wv)
    exact ⟨h.unop, Quiver.Hom.op_inj h₀, fun k k₀ ↦
      Quiver.Hom.op_inj (hu k.op (congrArg Quiver.Hom.op k₀))⟩

/-- `ALGD-C0-DUAL-01` (命題 1, p.4).
If `⟨u, p₀, p₁⟩` and `⟨v, q₀, q₁⟩` are coproducts of `a` and `b`, then `u ≅ v`. -/
theorem nonempty_iso_of_isCoproduct {a b u v : C} {p₀ : a ⟶ u} {p₁ : b ⟶ u} {q₀ : a ⟶ v}
    {q₁ : b ⟶ v} (hp : IsCoproduct p₀ p₁) (hq : IsCoproduct q₀ q₁) : Nonempty (u ≅ v) := by
  obtain ⟨hp⟩ := (isCoproduct_iff _ _).1 hp
  obtain ⟨hq⟩ := (isCoproduct_iff _ _).1 hq
  exact ⟨hp.coconePointUniqueUpToIso hq⟩

/-- `ALGD-C0-DUAL-02` (命題 2, p.4).
In a commutative diagram with top row `a →f b →g c`, bottom row `x →f' y →g' z` and vertical maps
`α : a → x`, `β : b → y`, `γ : c → z`, suppose the left square is a pushout. Then the right
square is a pushout if and only if the outer rectangle is. -/
theorem pushout_pasting {a b c x y z : C} {f : a ⟶ b} {g : b ⟶ c} {f' : x ⟶ y} {g' : y ⟶ z}
    {α : a ⟶ x} {β : b ⟶ y} {γ : c ⟶ z} (hr : g ≫ γ = β ≫ g')
    (hl : IsPushoutOf α f f' β) :
    IsPushoutOf β g g' γ ↔ IsPushoutOf α (f ≫ g) (f' ≫ g') γ := by
  rw [isPushoutOf_iff, isPushoutOf_iff] at *
  exact ⟨fun h ↦ ((IsPushout.paste_horiz_iff hl.flip hr).2 h.flip).flip,
    fun h ↦ ((IsPushout.paste_horiz_iff hl.flip hr).1 h.flip).flip⟩

/-- `ALGD-C0-DUAL-03` (命題 3, p.4).
If `C` has coproducts and coequalizers, then `C` has pushouts. -/
theorem has_pushouts
    (hc : ∀ a b : C, ∃ (u : C) (p₀ : a ⟶ u) (p₁ : b ⟶ u), IsCoproduct p₀ p₁)
    (he : ∀ {a b : C} (f g : a ⟶ b), ∃ (u : C) (e : b ⟶ u), IsCoequalizerOf f g e) :
    ∀ {a b c : C} (f : c ⟶ a) (g : c ⟶ b), ∃ (u : C) (p₀ : a ⟶ u) (p₁ : b ⟶ u),
      IsPushoutOf f g p₀ p₁ := by
  have : HasBinaryCoproducts C := @hasBinaryCoproducts_of_hasColimit_pair C _ fun {a b} ↦ by
    obtain ⟨u, p₀, p₁, h⟩ := hc a b
    exact ⟨⟨⟨_, ((isCoproduct_iff p₀ p₁).1 h).some⟩⟩⟩
  have : HasCoequalizers C := @hasCoequalizers_of_hasColimit_parallelPair C _ fun {a b f g} ↦ by
    obtain ⟨u, e, h⟩ := he f g
    obtain ⟨w, ⟨l⟩⟩ := (isCoequalizerOf_iff _ _ _).1 h
    exact ⟨⟨⟨_, l⟩⟩⟩
  have := hasPushouts_of_hasBinaryCoproducts_of_hasCoequalizers C
  intro a b c f g
  exact ⟨_, _, _, (isPushoutOf_iff _ _ _ _).2 (IsPushout.of_hasPushout f g)⟩

/-- `ALGD-C0-DUAL-04` (例 4, p.4).
In `Set`, the disjoint union `X ⨿ Y` with the canonical injections is a coproduct of `X` and `Y`
(the source's `(X × {0}) ∪ (Y × {1})` is `X ⊕ Y`). For `f, g : X → Y`, let `∼` be the smallest
equivalence relation on `Y` containing `R = {⟨f(x), g(x)⟩ | x ∈ X}`; the quotient map
`Y → Y/∼` is a coequalizer of `f` and `g`. -/
theorem types_examples :
    (∀ X Y : Type u, IsCoproduct (TypeCat.ofHom (Sum.inl : X → X ⊕ Y))
      (TypeCat.ofHom (Sum.inr : Y → X ⊕ Y))) ∧
      ∀ {X Y : Type u} (f g : X ⟶ Y),
        IsCoequalizerOf f g (TypeCat.ofHom (Quotient.mk
          (Relation.EqvGen.setoid fun y y' : Y ↦ ∃ x, f x = y ∧ g x = y'))) := by
  refine ⟨fun X Y v q₀ q₁ ↦ ⟨TypeCat.ofHom (Sum.elim q₀ q₁), ⟨rfl, rfl⟩, fun h ⟨h₀, h₁⟩ ↦ ?_⟩,
    fun f g ↦ ⟨?_, fun v e w ↦ ?_⟩⟩
  · ext (x | y)
    · exact congrArg (fun φ : X ⟶ v ↦ φ x) h₀.symm
    · exact congrArg (fun φ : Y ⟶ v ↦ φ y) h₁.symm
  · ext x
    exact Quotient.sound (Relation.EqvGen.rel _ _ ⟨x, rfl, rfl⟩)
  · have hw : ∀ x, e (f x) = e (g x) := fun x ↦ congrArg (fun φ : _ ⟶ v ↦ φ x) w
    have hR : ∀ y y', Relation.EqvGen (fun y y' ↦ ∃ x, f x = y ∧ g x = y') y y' → e y = e y' := by
      intro y y' hyy'
      induction hyy' with
      | rel _ _ h =>
        obtain ⟨x, rfl, rfl⟩ := h
        exact hw x
      | refl => rfl
      | symm _ _ _ ih => exact ih.symm
      | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂
    refine ⟨TypeCat.ofHom (Quotient.lift e hR), rfl, fun h hh ↦ ?_⟩
    ext ⟨y⟩
    exact (congrArg (fun φ : _ ⟶ v ↦ φ y) hh).symm

section Grp

variable {G H K : GrpCat.{u}}

/-- The family of the two groups `G` (index `false`) and `H` (index `true`). -/
abbrev pairFamily (G H : GrpCat.{u}) (i : Bool) : GrpCat.{u} :=
  cond i H G

/-- A pair of homomorphisms `G → v`, `H → v` as a family indexed by `Bool`. -/
def pairHom {v : GrpCat.{u}} (q₀ : G ⟶ v) (q₁ : H ⟶ v) : ∀ i, pairFamily G H i →* v
  | false => q₀.hom
  | true => q₁.hom

/-- A pair of homomorphisms `K → G`, `K → H` as a family indexed by `Bool`. -/
def pairHom' (f : K ⟶ G) (g : K ⟶ H) : ∀ i, K →* pairFamily G H i
  | false => f.hom
  | true => g.hom

/-- `ALGD-C0-DUAL-05` (例 5, p.4).
In `Grp`, the free product `G ∗ H` with its two inclusions is a coproduct of `G` and `H`, and for
`f : K → G` and `g : K → H` the amalgamated product of `G` and `H` over `K`
(`Monoid.PushoutI` over the two-element index set) is a pushout of `f` and `g`. -/
theorem grp_examples (f : K ⟶ G) (g : K ⟶ H) :
    IsCoproduct (u := GrpCat.of (Monoid.Coprod G H)) (GrpCat.ofHom Monoid.Coprod.inl)
      (GrpCat.ofHom Monoid.Coprod.inr) ∧
    IsPushoutOf (u := GrpCat.of (Monoid.PushoutI (pairHom' f g))) f g
      (GrpCat.ofHom (Monoid.PushoutI.of (φ := pairHom' f g) false))
      (GrpCat.ofHom (Monoid.PushoutI.of (φ := pairHom' f g) true)) := by
  refine ⟨fun v q₀ q₁ ↦ ⟨GrpCat.ofHom (Monoid.Coprod.lift q₀.hom q₁.hom),
    ⟨by ext; simp, by ext; simp⟩, fun h ⟨h₀, h₁⟩ ↦ ?_⟩, ?_, fun v q₀ q₁ w ↦ ?_⟩
  · ext1
    apply Monoid.Coprod.hom_ext
    · ext x
      simpa using (congrArg (fun φ : G ⟶ v ↦ φ x) h₀).symm
    · ext x
      simpa using (congrArg (fun φ : H ⟶ v ↦ φ x) h₁).symm
  · ext x
    exact (DFunLike.congr_fun (Monoid.PushoutI.of_comp_eq_base (φ := pairHom' f g) false) x).trans
      (DFunLike.congr_fun (Monoid.PushoutI.of_comp_eq_base (φ := pairHom' f g) true) x).symm
  · have hf : ∀ i : Bool, (pairHom q₀ q₁ i).comp (pairHom' f g i) = (f ≫ q₀).hom := by
      rintro (_ | _)
      · rfl
      · exact congrArg GrpCat.Hom.hom w.symm
    refine ⟨GrpCat.ofHom (Monoid.PushoutI.lift (pairHom q₀ q₁) _ hf),
      ⟨by ext; simp [pairHom], by ext; simp [pairHom]⟩, fun h ⟨h₀, h₁⟩ ↦ ?_⟩
    ext1
    apply Monoid.PushoutI.hom_ext_nonempty
    rintro (_ | _) <;> ext x
    · simpa [pairHom] using (congrArg (fun φ : G ⟶ v ↦ φ x) h₀).symm
    · simpa [pairHom] using (congrArg (fun φ : H ⟶ v ↦ φ x) h₁).symm

end Grp

/-- `ALGD-C0-DUAL-06` (例 6, p.4).
In `Ab`, the direct sum `A ⊕ B` (the product group with the two inclusions) is a coproduct of
`A` and `B`. -/
theorem ab_isCoproduct (A B : AddCommGrpCat.{u}) :
    IsCoproduct (u := AddCommGrpCat.of (A × B)) (AddCommGrpCat.ofHom (AddMonoidHom.inl A B))
      (AddCommGrpCat.ofHom (AddMonoidHom.inr A B)) := by
  intro v q₀ q₁
  refine ⟨AddCommGrpCat.ofHom (q₀.hom.coprod q₁.hom), ⟨by ext; simp, by ext; simp⟩,
    fun h ⟨h₀, h₁⟩ ↦ ?_⟩
  ext1
  rw [← AddMonoidHom.coprod_unique h.hom]
  congr 1
  · ext x
    simpa using (congrArg (fun φ : A ⟶ v ↦ φ x) h₀).symm
  · ext x
    simpa using (congrArg (fun φ : B ⟶ v ↦ φ x) h₁).symm

/-- `ALGD-C0-DUAL-07` (例 7, p.4).
In `Top`, the disjoint union space `X ⊕ Y` (sum topology) with the two inclusions is a coproduct
of `X` and `Y`. -/
theorem top_isCoproduct (X Y : TopCat.{u}) :
    IsCoproduct (u := TopCat.of (X ⊕ Y)) (TopCat.ofHom ⟨Sum.inl, continuous_inl⟩)
      (TopCat.ofHom ⟨Sum.inr, continuous_inr⟩) := by
  intro v q₀ q₁
  refine ⟨TopCat.ofHom ⟨Sum.elim q₀ q₁, q₀.hom.continuous.sumElim q₁.hom.continuous⟩,
    ⟨rfl, rfl⟩, fun h ⟨h₀, h₁⟩ ↦ ?_⟩
  ext (x | y)
  · exact congrArg (fun φ : X ⟶ v ↦ φ x) h₀.symm
  · exact congrArg (fun φ : Y ⟶ v ↦ φ y) h₁.symm

/-! ## 2. Monomorphisms and epimorphisms -/

/-- `ALGD-C0-DUAL-D05` (定義 (モノ射), p.5).
`f : a → b` is a monomorphism iff `f ∘ g = f ∘ h` implies `g = h` for all `g, h : c → a`. -/
theorem mono_iff {a b : C} (f : a ⟶ b) :
    Mono f ↔ ∀ (c : C) (g h : c ⟶ a), g ≫ f = h ≫ f → g = h :=
  ⟨fun _ _ _ _ w ↦ (cancel_mono f).1 w, fun H ↦ ⟨fun g h w ↦ H _ g h w⟩⟩

/-- `ALGD-C0-DUAL-D06` (定義 (エピ射), p.5).
`f : a → b` is an epimorphism iff `g ∘ f = h ∘ f` implies `g = h` for all `g, h : b → c`. -/
theorem epi_iff {a b : C} (f : a ⟶ b) :
    Epi f ↔ ∀ (c : C) (g h : b ⟶ c), f ≫ g = f ≫ h → g = h :=
  ⟨fun _ _ _ _ w ↦ (cancel_epi f).1 w, fun H ↦ ⟨fun g h w ↦ H _ g h w⟩⟩

/-- `ALGD-C0-DUAL-R02` (prose after 定義 (エピ射), p.5).
Monomorphisms and epimorphisms are dual: `f` is mono in `C` iff `f^op` is epi in `C^op`, and `f`
is epi in `C` iff `f^op` is mono in `C^op`. -/
theorem mono_iff_epi_op {a b : C} (f : a ⟶ b) : (Mono f ↔ Epi f.op) ∧ (Epi f ↔ Mono f.op) :=
  ⟨(op_epi_iff f).symm, (op_mono_iff f).symm⟩

/-- `ALGD-C0-DUAL-08` (例 8, p.5).
In `Set`, the monomorphisms are the injective maps and the epimorphisms are the surjective
maps. -/
theorem types_mono_epi {X Y : Type u} (f : X ⟶ Y) :
    (Mono f ↔ Function.Injective f) ∧ (Epi f ↔ Function.Surjective f) :=
  ⟨mono_iff_injective f, epi_iff_surjective f⟩

/-- The inclusion `i : ℤ → ℚ` in `CRing`. -/
abbrev intToRat : CommRingCat.of ℤ ⟶ CommRingCat.of ℚ :=
  CommRingCat.ofHom (Int.castRingHom ℚ)

/-- `ALGD-C0-DUAL-09` (例 9, p.5).
In `CRing`, the inclusion `i : ℤ → ℚ` is an epimorphism but is not surjective. -/
theorem intToRat_epi_not_surjective : Epi intToRat ∧ ¬ Function.Surjective intToRat := by
  refine ⟨?_, fun h ↦ ?_⟩
  · have := IsLocalization.epi (nonZeroDivisors ℤ) ℚ
    rwa [algebraMap_int_eq] at this
  · have key : ∀ m : ℤ, (m : ℚ) ≠ 1 / 2 := by
      intro m hm
      have h2 : ((2 * m : ℤ) : ℚ) = ((1 : ℤ) : ℚ) := by
        push_cast
        rw [hm]
        norm_num
      have : 2 * m = 1 := Int.cast_injective h2
      omega
    obtain ⟨n, hn⟩ := h (1 / 2)
    exact key n hn

/-- `ALGD-C0-DUAL-10` (命題 10, pp.5–6).
For `f : a → b` and `g : b → c`: (1) if `f`, `g` are mono, so is `g ∘ f`; (2) if `g ∘ f` is mono,
so is `f`; (3) if `f`, `g` are epi, so is `g ∘ f`; (4) if `g ∘ f` is epi, so is `g`. -/
theorem mono_epi_comp {a b c : C} (f : a ⟶ b) (g : b ⟶ c) :
    (Mono f → Mono g → Mono (f ≫ g)) ∧ (Mono (f ≫ g) → Mono f) ∧
      (Epi f → Epi g → Epi (f ≫ g)) ∧ (Epi (f ≫ g) → Epi g) :=
  ⟨fun _ _ ↦ mono_comp f g, fun _ ↦ mono_of_mono f g, fun _ _ ↦ epi_comp f g,
    fun _ ↦ epi_of_epi f g⟩

/-- `ALGD-C0-DUAL-11` (命題 11, p.6).
Every isomorphism is a monomorphism and an epimorphism. -/
theorem mono_epi_of_isIso {a b : C} (f : a ⟶ b) [IsIso f] : Mono f ∧ Epi f :=
  ⟨inferInstance, inferInstance⟩

/-- `ALGD-C0-DUAL-12` (例 12, p.6).
Mono and epi together do not imply iso: `i : ℤ → ℚ` in `CRing` is mono and epi but not an
isomorphism. -/
theorem intToRat_mono_epi_not_isIso : Mono intToRat ∧ Epi intToRat ∧ ¬ IsIso intToRat := by
  refine ⟨ConcreteCategory.mono_of_injective _ (Int.cast_injective (α := ℚ)),
    intToRat_epi_not_surjective.1, fun h ↦ intToRat_epi_not_surjective.2 ?_⟩
  exact ((ConcreteCategory.isIso_iff_bijective intToRat).1 h).2

/-- `ALGD-C0-DUAL-13` (命題 13, p.6).
If `1` is a terminal object, every morphism `f : 1 → a` is a monomorphism. -/
theorem mono_from_terminal {t a : C} (ht : IsTerminal t) (f : t ⟶ a) : Mono f :=
  ht.mono_from f

/-- `ALGD-C0-DUAL-14` (命題 14, p.7).
`f : a → b` is a monomorphism iff the square with `id_a` on two sides and `f` on the other two is
a pullback. -/
theorem mono_iff_isPullback' {a b : C} (f : a ⟶ b) :
    Mono f ↔ IsPullback (𝟙 a) (𝟙 a) f f :=
  mono_iff_isPullback f

/-- `ALGD-C0-DUAL-15` (命題 15, pp.7–8).
If `f : a → c` is mono and `⟨a ×_c b, p₀, p₁⟩` is a pullback of `f` and `g : b → c`, then `p₁` is
mono: the pullback of a monomorphism is a monomorphism. -/
theorem mono_of_isPullback {a b c u : C} {f : a ⟶ c} {g : b ⟶ c} {p₀ : u ⟶ a} {p₁ : u ⟶ b}
    (h : IsPullback p₀ p₁ f g) [Mono f] : Mono p₁ :=
  h.mono_snd_of_mono

/-- `ALGD-C0-DUAL-16` (命題 16, p.8).
If `f : a → b` is an equalizer of `g, h : b → c`, then `f` is a monomorphism. -/
theorem mono_of_isEqualizer {a b c : C} {f : a ⟶ b} {g h : b ⟶ c} (w : f ≫ g = f ≫ h)
    (hf : IsLimit (Fork.ofι f w)) : Mono f :=
  Fork.IsLimit.mono hf

/-- `ALGD-C0-DUAL-17` (命題 17, p.9).
If `0` is an initial object, every morphism `f : a → 0` is an epimorphism. -/
theorem epi_to_initial {i a : C} (hi : IsInitial i) (f : a ⟶ i) : Epi f :=
  hi.epi_to f

/-- `ALGD-C0-DUAL-18` (命題 18, p.9).
`f : a → b` is an epimorphism iff the square with `f` on two sides and `id_b` on the other two is
a pushout. -/
theorem epi_iff_isPushout' {a b : C} (f : a ⟶ b) :
    Epi f ↔ IsPushoutOf f f (𝟙 b) (𝟙 b) := by
  rw [isPushoutOf_iff]
  exact epi_iff_isPushout f

/-- `ALGD-C0-DUAL-19` (命題 19, p.9).
If `f : c → a` is epi and `⟨a ⨿_c b, p₀, p₁⟩` is a pushout of `f` and `g : c → b`, then `p₁` is
epi: the pushout of an epimorphism is an epimorphism. -/
theorem epi_of_isPushout {a b c u : C} {f : c ⟶ a} {g : c ⟶ b} {p₀ : a ⟶ u} {p₁ : b ⟶ u}
    (h : IsPushoutOf f g p₀ p₁) [Epi f] : Epi p₁ :=
  ((isPushoutOf_iff _ _ _ _).1 h).epi_inr_of_epi

/-- `ALGD-C0-DUAL-20` (命題 20, p.9).
If `f : b → c` is a coequalizer of `g, h : a → b`, then `f` is an epimorphism. -/
theorem epi_of_isCoequalizer {a b c : C} {g h : a ⟶ b} {f : b ⟶ c}
    (hf : IsCoequalizerOf g h f) : Epi f := by
  obtain ⟨w, ⟨l⟩⟩ := (isCoequalizerOf_iff _ _ _).1 hf
  exact Cofork.IsColimit.epi l

/-! ## Axiom audit

Each verified declaration must depend only on Lean's standard axioms. The expected
output is pinned with `#guard_msgs`, so `lake build` fails if it changes. -/

/-- info: 'ProjectEpisteme.AlgD.Duality.IsCoproduct' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms IsCoproduct

/-- info: 'ProjectEpisteme.AlgD.Duality.IsInitialObj' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms IsInitialObj

/-- info: 'ProjectEpisteme.AlgD.Duality.IsPushoutOf' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms IsPushoutOf

/-- info: 'ProjectEpisteme.AlgD.Duality.IsCoequalizerOf' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms IsCoequalizerOf

/-- info: 'ProjectEpisteme.AlgD.Duality.dual_iff' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms dual_iff

/-- info: 'ProjectEpisteme.AlgD.Duality.nonempty_iso_of_isCoproduct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms nonempty_iso_of_isCoproduct

/-- info: 'ProjectEpisteme.AlgD.Duality.pushout_pasting' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms pushout_pasting

/-- info: 'ProjectEpisteme.AlgD.Duality.has_pushouts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms has_pushouts

/-- info: 'ProjectEpisteme.AlgD.Duality.types_examples' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms types_examples

/-- info: 'ProjectEpisteme.AlgD.Duality.grp_examples' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms grp_examples

/-- info: 'ProjectEpisteme.AlgD.Duality.ab_isCoproduct' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms ab_isCoproduct

/-- info: 'ProjectEpisteme.AlgD.Duality.top_isCoproduct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms top_isCoproduct

/-- info: 'ProjectEpisteme.AlgD.Duality.mono_iff' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms mono_iff

/-- info: 'ProjectEpisteme.AlgD.Duality.epi_iff' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms epi_iff

/-- info: 'ProjectEpisteme.AlgD.Duality.mono_iff_epi_op' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms mono_iff_epi_op

/-- info: 'ProjectEpisteme.AlgD.Duality.types_mono_epi' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms types_mono_epi

/-- info: 'ProjectEpisteme.AlgD.Duality.intToRat_epi_not_surjective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms intToRat_epi_not_surjective

/-- info: 'ProjectEpisteme.AlgD.Duality.mono_epi_comp' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms mono_epi_comp

/-- info: 'ProjectEpisteme.AlgD.Duality.mono_epi_of_isIso' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms mono_epi_of_isIso

/-- info: 'ProjectEpisteme.AlgD.Duality.intToRat_mono_epi_not_isIso' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms intToRat_mono_epi_not_isIso

/-- info: 'ProjectEpisteme.AlgD.Duality.mono_from_terminal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms mono_from_terminal

/-- info: 'ProjectEpisteme.AlgD.Duality.mono_iff_isPullback'' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms mono_iff_isPullback'

/-- info: 'ProjectEpisteme.AlgD.Duality.mono_of_isPullback' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms mono_of_isPullback

/-- info: 'ProjectEpisteme.AlgD.Duality.mono_of_isEqualizer' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms mono_of_isEqualizer

/-- info: 'ProjectEpisteme.AlgD.Duality.epi_to_initial' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms epi_to_initial

/-- info: 'ProjectEpisteme.AlgD.Duality.epi_iff_isPushout'' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms epi_iff_isPushout'

/-- info: 'ProjectEpisteme.AlgD.Duality.epi_of_isPushout' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms epi_of_isPushout

/-- info: 'ProjectEpisteme.AlgD.Duality.epi_of_isCoequalizer' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms epi_of_isCoequalizer

/-- info: 'ProjectEpisteme.AlgD.Duality.isCoproduct_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms isCoproduct_iff

/-- info: 'ProjectEpisteme.AlgD.Duality.isInitialObj_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms isInitialObj_iff

/-- info: 'ProjectEpisteme.AlgD.Duality.isPushoutOf_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms isPushoutOf_iff

/-- info: 'ProjectEpisteme.AlgD.Duality.isCoequalizerOf_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms isCoequalizerOf_iff

end ProjectEpisteme.AlgD.Duality
