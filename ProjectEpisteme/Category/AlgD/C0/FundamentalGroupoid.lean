/-
Copyright (c) 2026 Masahiko G. Yamada. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.AlgebraicTopology.FundamentalGroupoid.FundamentalGroup
public import Mathlib.CategoryTheory.Category.Cat
public import Mathlib.CategoryTheory.Conj
public import Mathlib.CategoryTheory.Functor.ReflectsIso.Basic
public import Mathlib.CategoryTheory.Groupoid.Grpd.Basic
public import Mathlib.CategoryTheory.IsoCat
public import Mathlib.CategoryTheory.ObjectProperty.FullSubcategory
public import Mathlib.CategoryTheory.SingleObj

/-!
# alg-d, Chapter 0: 例: 基本亜群 (Example: the fundamental groupoid)

Source: alg-d, 「全ての概念はKan拡張である」, Chapter 0, `fundamental_groupoid.pdf`
(<https://alg-d.com/math/kan_extension/fundamental_groupoid.pdf>), printed date 2026-05-12,
SHA-256 `2fd1421bdf84953a398ef37d1ed5c42bc52f0fafa57465b26b06851ed3699acc`,
retrieved 2026-11-26. Ledger: `docs/ledger/algd/C0-FUNDGPD.md`.

## Conventions

* `I` is mathlib's `unitInterval`. A path from `a` to `b` is `Path a b`; the source's `q ∗ p`
  (first `p`, then `q`) is `p.trans q`, and `p̄` is `p.symm`.
* A homotopy of paths is `Path.Homotopy p q`, whose first coordinate is the homotopy parameter
  `s`, as in the source; `p ∼ q` is `Path.Homotopic p q`.
* `Π(X)` is mathlib's `FundamentalGroupoid X`, whose objects wrap the points of `X`; the source's
  `[q] ∘ [p]` is `[p] ≫ [q]`.
* `CAT` is `Cat`, and `GPD ⊂ CAT` is the full subcategory of the categories that are groupoids
  (`IsGroupoid`), as in the source; mathlib's `Grpd` bundles chosen inverses instead.
* `π₁(X, A)` is the full subcategory of `Π(X)` on the points in `A`, as in the source. mathlib's
  fundamental group `FundamentalGroup X a` is the automorphism group of `a` in `Π(X)`.
-/

@[expose] public section

namespace ProjectEpisteme.AlgD.FundGpd

open CategoryTheory unitInterval

universe v u

variable {X : Type u} [TopologicalSpace X]

/-! ## Paths and homotopies -/

/-- `ALGD-C0-FUNDGPD-D01` (定義, p.1).
A path from `a` to `b` is a continuous map `p : I → X` with `p(0) = a` and `p(1) = b`: every
`Path a b` is such a map, and every such map is a `Path a b`. -/
theorem path_iff (a b : X) :
    (∀ p : Path a b, Continuous p ∧ p 0 = a ∧ p 1 = b) ∧
      ∀ p : I → X, Continuous p → p 0 = a → p 1 = b → ∃ γ : Path a b, ⇑γ = p :=
  ⟨fun p ↦ ⟨p.continuous, p.source, p.target⟩,
    fun p hp h₀ h₁ ↦ ⟨⟨⟨p, hp⟩, h₀, h₁⟩, rfl⟩⟩

/-- `ALGD-C0-FUNDGPD-01` (例 1, p.1).
The constant map `c_a(t) = a` is a path from `a` to `a`. -/
theorem refl_apply (a : X) (t : I) : Path.refl a t = a :=
  rfl

/-- `ALGD-C0-FUNDGPD-02` (例 2, p.1).
For a path `p` from `a` to `b` and a path `q` from `b` to `c`, the path `q ∗ p` from `a` to `c` is
`(q ∗ p)(t) = p(2t)` for `t ≤ 1/2` and `q(2t − 1)` for `t > 1/2`. -/
theorem trans_apply {a b c : X} (p : Path a b) (q : Path b c) (t : I) :
    (p.trans q) t =
      if h : (t : ℝ) ≤ 1 / 2 then p ⟨2 * t, (mul_pos_mem_iff zero_lt_two).2 ⟨t.2.1, h⟩⟩
      else q ⟨2 * t - 1, two_mul_sub_one_mem_iff.2 ⟨(not_le.1 h).le, t.2.2⟩⟩ :=
  Path.trans_apply p q t

/-- `ALGD-C0-FUNDGPD-03` (例 3, p.1).
For a path `p` from `a` to `b`, `p̄(t) = p(1 − t)` is a path from `b` to `a`. -/
theorem symm_apply {a b : X} (p : Path a b) (t : I) : p.symm t = p ⟨1 - t, (σ t).2⟩ :=
  rfl

/-- `ALGD-C0-FUNDGPD-D02` (定義, p.2).
A homotopy from `p` to `q` (paths from `a` to `b`) is a continuous `H : I² → X` with
`H(0, t) = p(t)`, `H(1, t) = q(t)`, `H(s, 0) = a` and `H(s, 1) = b`: every `Path.Homotopy p q`
is such a map, and every such map is one. -/
theorem homotopy_iff {a b : X} (p q : Path a b) :
    (∀ H : Path.Homotopy p q, Continuous H ∧ (∀ t, H (0, t) = p t) ∧ (∀ t, H (1, t) = q t) ∧
      (∀ s, H (s, 0) = a) ∧ ∀ s, H (s, 1) = b) ∧
      ∀ H : I × I → X, Continuous H → (∀ t, H (0, t) = p t) → (∀ t, H (1, t) = q t) →
        (∀ s, H (s, 0) = a) → (∀ s, H (s, 1) = b) → ∃ F : Path.Homotopy p q, ⇑F = H := by
  refine ⟨fun H ↦ ⟨H.continuous, H.apply_zero, H.apply_one, H.source, H.target⟩, ?_⟩
  intro H hH h₀ h₁ ha hb
  refine ⟨{ toFun := H
            continuous_toFun := hH
            map_zero_left := h₀
            map_one_left := h₁
            prop' := ?_ }, rfl⟩
  intro s t ht
  rcases ht with rfl | rfl
  · exact (ha s).trans p.source.symm
  · exact (hb s).trans p.target.symm

/-- `ALGD-C0-FUNDGPD-D03` (定義, p.2).
`p` and `q` are homotopic, `p ∼ q`, when a homotopy from `p` to `q` exists. -/
theorem homotopic_iff {a b : X} (p q : Path a b) : p.Homotopic q ↔ Nonempty (p.Homotopy q) :=
  Iff.rfl

/-- `ALGD-C0-FUNDGPD-R01` (prose, p.2).
Homotopy `∼` is an equivalence relation on `Path(a, b)`. -/
theorem homotopic_equivalence (a b : X) : Equivalence (@Path.Homotopic X _ a b) :=
  Path.Homotopic.equivalence

/-! ## The fundamental groupoid -/

/-- `ALGD-C0-FUNDGPD-D04` (定義, p.2).
The fundamental groupoid `Π(X)` has the points of `X` as objects, `Path(a, b)/∼` as morphisms
`a → b`, composition `[q] ∘ [p] = [q ∗ p]` and identities `id_a = [c_a]`. -/
theorem fundamentalGroupoid_def :
    Nonempty (FundamentalGroupoid X ≃ X) ∧
      (∀ a b : X, ((⟨a⟩ : FundamentalGroupoid X) ⟶ ⟨b⟩) = Path.Homotopic.Quotient a b) ∧
      (∀ {a b c : X} (p : Path a b) (q : Path b c),
        (FundamentalGroupoid.fromPath ⟦p⟧ ≫ FundamentalGroupoid.fromPath ⟦q⟧ :
          (⟨a⟩ : FundamentalGroupoid X) ⟶ ⟨c⟩) = FundamentalGroupoid.fromPath ⟦p.trans q⟧) ∧
      ∀ a : X, 𝟙 (⟨a⟩ : FundamentalGroupoid X) = FundamentalGroupoid.fromPath ⟦Path.refl a⟧ :=
  ⟨⟨FundamentalGroupoid.equiv X⟩, fun _ _ ↦ rfl, fun _ _ ↦ rfl, fun _ ↦ rfl⟩

/-- `ALGD-C0-FUNDGPD-D05` (定義, p.2).
A groupoid is a category in which every morphism is an isomorphism: mathlib's `IsGroupoid`. -/
theorem isGroupoid_iff (C : Type u) [Category.{v} C] :
    IsGroupoid C ↔ ∀ {a b : C} (f : a ⟶ b), IsIso f :=
  ⟨fun _ _ _ _ ↦ inferInstance, fun h ↦ ⟨fun f ↦ h f⟩⟩

/-- `ALGD-C0-FUNDGPD-04` (命題 4, p.2).
`Π(X)` is a groupoid: the inverse of `[p]` is `[p̄]`. -/
theorem fundamentalGroupoid_isGroupoid :
    IsGroupoid (FundamentalGroupoid X) ∧
      ∀ {a b : X} (p : Path a b),
        inv (FundamentalGroupoid.fromPath ⟦p⟧ : (⟨a⟩ : FundamentalGroupoid X) ⟶ ⟨b⟩) =
          FundamentalGroupoid.fromPath ⟦p.symm⟧ :=
  ⟨inferInstance, fun p ↦ by
    rw [← Groupoid.inv_eq_inv]
    rfl⟩

/-- `ALGD-C0-FUNDGPD-R02` (prose, p.3).
A continuous map `F : X → Y` defines a functor `Π(F) : Π(X) → Π(Y)` with `Π(F)(a) = F(a)` and
`Π(F)([p]) = [F ∘ p]`. -/
theorem map_functor {Y : Type u} [TopologicalSpace Y] (F : C(X, Y)) :
    (∀ a : X, (FundamentalGroupoid.map F).obj ⟨a⟩ = ⟨F a⟩) ∧
      ∀ {a b : X} (p : Path a b),
        (FundamentalGroupoid.map F).map (FundamentalGroupoid.fromPath ⟦p⟧) =
          FundamentalGroupoid.fromPath ⟦p.map F.continuous⟧ :=
  ⟨fun _ ↦ rfl, fun _ ↦ rfl⟩

/-- `ALGD-C0-FUNDGPD-05` (定理 5, p.3).
`Π` is a functor `Top → CAT`: `Π(id_X) = id_{Π(X)}` and `Π(G ∘ F) = Π(G) ∘ Π(F)`. -/
theorem fundamentalGroupoid_functor :
    (∀ X : TopCat.{u}, (FundamentalGroupoid.fundamentalGroupoidFunctor ⋙ Grpd.forgetToCat).map
        (𝟙 X) = 𝟙 _) ∧
      ∀ {X Y Z : TopCat.{u}} (F : X ⟶ Y) (G : Y ⟶ Z),
        (FundamentalGroupoid.fundamentalGroupoidFunctor ⋙ Grpd.forgetToCat).map (F ≫ G) =
          (FundamentalGroupoid.fundamentalGroupoidFunctor ⋙ Grpd.forgetToCat).map F ≫
            (FundamentalGroupoid.fundamentalGroupoidFunctor ⋙ Grpd.forgetToCat).map G :=
  ⟨fun X ↦ CategoryTheory.Functor.map_id _ X, fun F G ↦ CategoryTheory.Functor.map_comp _ F G⟩

/-- `ALGD-C0-FUNDGPD-D06` (prose, p.3).
`GPD ⊂ CAT`: the full subcategory of the categories that are groupoids. -/
abbrev GPD : Type (u + 1) :=
  ObjectProperty.FullSubcategory fun C : Cat.{u, u} ↦ IsGroupoid C

/-- `ALGD-C0-FUNDGPD-R03` (prose, p.3).
By 命題 4, `Π` is a functor `Top → GPD`. -/
noncomputable def fundamentalGroupoidGPD : TopCat.{u} ⥤ GPD.{u} :=
  ObjectProperty.lift _ (FundamentalGroupoid.fundamentalGroupoidFunctor ⋙ Grpd.forgetToCat)
    fun X ↦ (fundamentalGroupoid_isGroupoid (X := X)).1

/-! ## Fundamental groups -/

/-- `ALGD-C0-FUNDGPD-D07` (定義, p.3).
For a set `A`, `π₁(X, A)` is the full subcategory of `Π(X)` on the points in `A`; `π₁(X, a)` is
`π₁(X, {a})`, the fundamental group of `X` at `a`. -/
abbrev pi1 (X : Type u) [TopologicalSpace X] (A : Set X) : Type u :=
  ObjectProperty.FullSubcategory fun x : FundamentalGroupoid X ↦ x.as ∈ A

/-- The full subcategory `{a} ⊂ C` on a single object. -/
abbrev single {C : Type u} [Category.{v} C] (a : C) : Type u :=
  ObjectProperty.FullSubcategory fun x : C ↦ x = a

/-- The comparison functor from the monoid `End a`, regarded as a category, to `{a}`. -/
def fromSingleObj {C : Type u} [Category.{v} C] (a : C) : SingleObj (End a) ⥤ single a where
  obj _ := ⟨a, rfl⟩
  map f := ObjectProperty.homMk f.asHom
  map_id _ := rfl
  map_comp _ _ := rfl

/-- `ALGD-C0-FUNDGPD-R04` (prose, pp.3–4).
For an object `a`, the full subcategory `{a}` has exactly one object, so it is a monoid: it is
isomorphic, as a category, to the monoid `End a`. If `C` is a groupoid, every morphism of `{a}` is
an isomorphism, so `{a}` is a group. -/
theorem single_monoid {C : Type u} [Category.{v} C] (a : C) :
    (∀ x y : single a, x = y) ∧ (fromSingleObj a).IsIso ∧
      (IsGroupoid C → IsGroupoid (single a)) := by
  have hobj : ∀ x y : single a, x = y := fun x y ↦
    ObjectProperty.FullSubcategory.ext (x.2.trans y.2.symm)
  refine ⟨hobj, ?_, fun _ ↦ ⟨fun {x y} f ↦ ?_⟩⟩
  · refine { faithful := ⟨fun {_ _} f g h ↦ ?_⟩, full := ⟨fun {_ _} g ↦ ⟨End.of g.hom, rfl⟩⟩
             bijective_obj := ⟨fun _ _ _ ↦ rfl, fun x ↦ ⟨SingleObj.star _, hobj _ _⟩⟩ }
    have := congrArg InducedCategory.Hom.hom h
    cases f
    cases g
    congr
  · exact isIso_of_reflects_iso f (ObjectProperty.ι _)

/-- `ALGD-C0-FUNDGPD-06` (命題 6, p.4).
The fundamental group `π₁(X, a)` is a group: every morphism of `π₁(X, a)` is an isomorphism, and
mathlib's fundamental group (the automorphisms of `a` in `Π(X)`) is a group. -/
theorem pi1_isGroupoid (a : X) : IsGroupoid (pi1 X {a}) ∧ Nonempty (Group (FundamentalGroup X a)) :=
  ⟨⟨fun f ↦ isIso_of_reflects_iso f (ObjectProperty.ι _)⟩, ⟨inferInstance⟩⟩

/-- `ALGD-C0-FUNDGPD-07` (命題 7, p.4).
An isomorphism `f : a → b` gives the monoid isomorphism `F(g) = f ∘ g ∘ f⁻¹` from `End a` to
`End b`, and so an isomorphism of the one-object categories `{a} ≅ {b}` (through R04). -/
theorem conj_isIso {C : Type u} [Category.{v} C] {a b : C} (f : a ≅ b) :
    (∀ g : End a, (f.conj g).asHom = f.inv ≫ g.asHom ≫ f.hom) ∧
      (SingleObj.mapHom (End a) (End b) f.conj.toMonoidHom).IsIso := by
  refine ⟨fun _ ↦ rfl, ?_⟩
  refine (IsoCat.isIso_functor
    { functor := SingleObj.mapHom (End a) (End b) f.conj.toMonoidHom
      inverse := SingleObj.mapHom (End b) (End a) f.conj.symm.toMonoidHom
      unit_eq := ?_
      counit_eq := ?_ })
  · refine CategoryTheory.Functor.ext (fun _ ↦ rfl) fun _ _ g ↦ ?_
    simp
  · refine CategoryTheory.Functor.ext (fun _ ↦ rfl) fun _ _ g ↦ ?_
    simp

/-- `ALGD-C0-FUNDGPD-08` (命題 8, p.4).
If there is a path from `a` to `b`, then `π₁(X, a) ≅ π₁(X, b)`. -/
theorem pi1_iso_of_path {a b : X} (h : Nonempty (Path a b)) :
    Nonempty (FundamentalGroup X a ≃* FundamentalGroup X b) :=
  h.map FundamentalGroup.fundamentalGroupMulEquivOfPath

/-- `ALGD-C0-FUNDGPD-09` (系 9, p.4).
If `X` is path-connected, then `π₁(X, a) ≅ π₁(X, b)` for all `a, b`. -/
theorem pi1_iso_of_pathConnected [PathConnectedSpace X] (a b : X) :
    Nonempty (FundamentalGroup X a ≃* FundamentalGroup X b) :=
  ⟨FundamentalGroup.fundamentalGroupMulEquivOfPathConnected a b⟩

/-! ## Axiom audit

Each verified declaration must depend only on Lean's standard axioms. The expected
output is pinned with `#guard_msgs`, so `lake build` fails if it changes. -/

/-- info: 'ProjectEpisteme.AlgD.FundGpd.path_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms path_iff

/-- info: 'ProjectEpisteme.AlgD.FundGpd.refl_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms refl_apply

/-- info: 'ProjectEpisteme.AlgD.FundGpd.trans_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms trans_apply

/-- info: 'ProjectEpisteme.AlgD.FundGpd.symm_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms symm_apply

/-- info: 'ProjectEpisteme.AlgD.FundGpd.homotopy_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms homotopy_iff

/-- info: 'ProjectEpisteme.AlgD.FundGpd.homotopic_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms homotopic_iff

/-- info: 'ProjectEpisteme.AlgD.FundGpd.homotopic_equivalence' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms homotopic_equivalence

/-- info: 'ProjectEpisteme.AlgD.FundGpd.fundamentalGroupoid_def' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms fundamentalGroupoid_def

/-- info: 'ProjectEpisteme.AlgD.FundGpd.isGroupoid_iff' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms isGroupoid_iff

/-- info: 'ProjectEpisteme.AlgD.FundGpd.fundamentalGroupoid_isGroupoid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms fundamentalGroupoid_isGroupoid

/-- info: 'ProjectEpisteme.AlgD.FundGpd.map_functor' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms map_functor

/-- info: 'ProjectEpisteme.AlgD.FundGpd.fundamentalGroupoid_functor' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms fundamentalGroupoid_functor

/-- info: 'ProjectEpisteme.AlgD.FundGpd.GPD' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms GPD

/-- info: 'ProjectEpisteme.AlgD.FundGpd.fundamentalGroupoidGPD' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms fundamentalGroupoidGPD

/-- info: 'ProjectEpisteme.AlgD.FundGpd.pi1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms pi1

/-- info: 'ProjectEpisteme.AlgD.FundGpd.single_monoid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms single_monoid

/-- info: 'ProjectEpisteme.AlgD.FundGpd.pi1_isGroupoid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms pi1_isGroupoid

/-- info: 'ProjectEpisteme.AlgD.FundGpd.conj_isIso' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms conj_isIso

/-- info: 'ProjectEpisteme.AlgD.FundGpd.pi1_iso_of_path' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms pi1_iso_of_path

/-- info: 'ProjectEpisteme.AlgD.FundGpd.pi1_iso_of_pathConnected' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms pi1_iso_of_pathConnected

end ProjectEpisteme.AlgD.FundGpd
