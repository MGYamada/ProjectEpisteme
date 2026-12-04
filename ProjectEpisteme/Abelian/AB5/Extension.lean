/-
Copyright (c) 2026 Masahiko G. Yamada. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import ProjectEpisteme.Abelian.AB5.Axioms

import Mathlib.CategoryTheory.Abelian.Refinements

/-!
# The second formulation of AB 5): extension of morphisms from a directed family of subobjects

Library layer of the Abelian track.

Source: A. Grothendieck, "Sur quelques points d'algèbre homologique", Tôhoku Math. J. 9 (1957),
§1.5, read in M. Barr's English translation, p. 9. Ledger: `docs/ledger/tohoku/TOHOKU.md`.

The paper states AB 5) as the equation `(∑ Aᵢ) ∩ B = ∑ (Aᵢ ∩ B)` for an increasing directed
family `(Aᵢ)` of subobjects of `A` and a subobject `B` of `A`, and then says that the axiom can
also be expressed thus: AB 3) holds, and if `A` is the supremum of an increasing directed family
of subobjects `Aᵢ`, and morphisms `uᵢ : Aᵢ ⟶ B` are given such that `uᵢ` is the restriction of
`uⱼ` whenever `Aᵢ ⊆ Aⱼ`, then there is a unique morphism `u : A ⟶ B` whose restriction to each
`Aᵢ` is `uᵢ`. The paper gives no proof. This file states the second formulation and proves that
it is equivalent to the first one, which is `Tohoku.AB5` of
`ProjectEpisteme/Abelian/AB5/Axioms.lean`.

The family is `P : ι → Subobject A` with `Directed (· ≤ ·) P`, as in `Tohoku.AB5`, and "`A` is
the supremum of the family" is `IsLUB (Set.range P) ⊤`. The restriction of `v : A ⟶ B` to `P i`
is `(P i).arrow ≫ v`, and the restriction of `u j` to `P i ≤ P j` is
`(P i).ofLE (P j) h ≫ u j`. The empty family is allowed: its supremum is the zero subobject, so
that `A` is a zero object. The statement uses only the order of `Subobject A` and its largest
element, so `Tohoku.AB5Extension` is defined for every category `C`, as `Tohoku.AB3` is; the
equivalence is for an abelian category.

## Main declarations

* `Tohoku.AB5Extension`: the second formulation, as a proposition on `C`.
* `Tohoku.hom_ext_of_isLUB_top`: the uniqueness of the extension, which holds in every abelian
  category: two morphisms from `A` that agree on every member of a family of subobjects with
  supremum `A` are equal.
* `Tohoku.AB5.existsUnique_extension`, `Tohoku.AB5.ab5Extension`: the first formulation implies
  the second one.
* `Tohoku.AB5Extension.mono_of_mono_arrow_comp`, `Tohoku.AB5Extension.isLUB_inf_of_isLUB_top`,
  `Tohoku.AB5Extension.ab5`: the second formulation implies the first one.
* `Tohoku.ab5_iff_ab5Extension`: the equivalence.

## The proofs

From the equation to the extension. Let `Γᵢ` be the graph of `uᵢ`, the subobject
`(inclusion, uᵢ) : Aᵢ ⟶ A ⊞ B` of `A ⊞ B`. The `Γᵢ` are an increasing directed family because
the `uᵢ` are compatible; let `Γ` be its supremum, which exists by AB 3). The projection
`Γ ⟶ A` is an epimorphism, because every `Aᵢ ⟶ A` factors through it and `A` is the supremum of
the `Aᵢ`. It is a monomorphism: its kernel is `Γ ∩ (0 ⊞ B)`, which by AB 5) is the supremum of
the `Γᵢ ∩ (0 ⊞ B)`, and these are zero because `Γᵢ ⟶ A` is a monomorphism. So `Γ ⟶ A` is an
isomorphism, and `u` is its inverse followed by the projection `Γ ⟶ B`.

From the extension to the equation, in three steps.

1. If `A` is the supremum of the increasing directed family `(Aᵢ)` and the restrictions to the
   `Aᵢ` of an epimorphism `g : A ⟶ Z` are monomorphisms, then `g` is an isomorphism
   (`AB5Extension.isIso_of_mono_arrow_comp`). The images `g(Aᵢ)` are an increasing directed
   family with supremum `Z`, and the morphisms `g(Aᵢ) ≅ Aᵢ ⟶ A` are compatible. Their extension
   `v : Z ⟶ A` has `g ≫ v = 𝟙 A`, by the uniqueness of the extension for the family `(Aᵢ)`.
2. If `A` is the supremum of the `Aᵢ` and `T ⊆ B` contains every `Aᵢ ∩ B`, then `A/T ⟶ A/B` is
   an epimorphism whose restrictions to the images of the `Aᵢ` in `A/T` are monomorphisms. By
   step 1 it is an isomorphism, so `B = T` (`AB5Extension.isLUB_inf_of_isLUB_top`).
3. A family with supremum `s` is a family of subobjects of the object `s` with supremum `s`,
   because the subobjects of `s` are the subobjects of `A` contained in `s`
   (`AB5Extension.ab5`).

## Size, choice and computability

`C : Type u` has its morphisms in `Type v`, and `w` is the universe of the index types
`ι : Type w` of the families, the same in `AB5.{w} C` and in `AB5Extension.{w} C`. No smallness
of the sets of subobjects is assumed: the suprema are stated with `IsLUB` and exist by AB 3).
Every declaration is a proposition. The statements and the proofs use mathlib's chosen
biproducts, images, cokernels, pullbacks and representatives of subobjects, so they depend on
`Classical.choice`.
-/

@[expose] public section

namespace ProjectEpisteme.Tohoku

open CategoryTheory Limits

universe w v u

variable (C : Type u) [Category.{v} C] [Abelian C]

/-- The second formulation of axiom AB 5) of Tôhoku §1.5, p. 9: AB 3) holds, and if `A` is the
supremum of an increasing directed family of subobjects `Aᵢ` and morphisms `uᵢ : Aᵢ ⟶ B` are
given such that `uᵢ` is the restriction of `uⱼ` whenever `Aᵢ ⊆ Aⱼ`, then there is a unique
morphism `u : A ⟶ B` whose restriction to each `Aᵢ` is `uᵢ`.

The family is `P : ι → Subobject A` with `Directed (· ≤ ·) P` and `IsLUB (Set.range P) ⊤`, the
restriction of `v : A ⟶ B` to `P i` is `(P i).arrow ≫ v`, and the restriction of `u j` to
`P i ≤ P j` is `(P i).ofLE (P j) h ≫ u j`. The first formulation is `AB5`, and
`ab5_iff_ab5Extension` is the equivalence of the two. -/
@[pp_with_univ]
structure AB5Extension : Prop where
  /-- Axiom AB 3) holds. -/
  ab3 : AB3.{w} C
  /-- If `A` is the supremum of a directed family `P` of subobjects of `A`, every family of
  morphisms `u i : P i ⟶ B` which is compatible with the inclusions `P i ≤ P j` is the family
  of the restrictions of a unique morphism `A ⟶ B`. -/
  existsUnique_extension : ∀ {A B : C} {ι : Type w} (P : ι → Subobject A),
    Directed (· ≤ ·) P → IsLUB (Set.range P) ⊤ → ∀ (u : ∀ i, (P i : C) ⟶ B),
    (∀ (i j : ι) (h : P i ≤ P j), (P i).ofLE (P j) h ≫ u j = u i) →
    ∃! v : A ⟶ B, ∀ i, (P i).arrow ≫ v = u i

variable {C}

/-! ## The uniqueness of the extension -/

/-- If `A` is the supremum of a family `P` of subobjects of `A`, two morphisms `A ⟶ B` that
have the same restriction to every `P i` are equal. This is the uniqueness in the second
formulation of AB 5) (Tôhoku §1.5, p. 9: "obviously unique"). It holds in every abelian
category and for every family: the kernel of the difference contains every `P i`. -/
theorem hom_ext_of_isLUB_top {A B : C} {ι : Type*} (P : ι → Subobject A)
    (hs : IsLUB (Set.range P) ⊤) {v v' : A ⟶ B}
    (h : ∀ i, (P i).arrow ≫ v = (P i).arrow ≫ v') : v = v' := by
  have hK : (kernelSubobject (v - v')).Factors (𝟙 A) := by
    refine Subobject.factors_of_le _ (hs.2 ?_) (Subobject.top_factors _)
    rintro _ ⟨i, rfl⟩
    exact le_kernelSubobject _ _ (by rw [Preadditive.comp_sub, h i, sub_self])
  rw [kernelSubobject_factors_iff, Category.id_comp] at hK
  exact sub_eq_zero.1 hK

/-! ## From the equation to the extension -/

/-- Under AB 5), if `A` is the supremum of an increasing directed family `P` of subobjects of
`A`, every family of morphisms `u i : P i ⟶ B` which is compatible with the inclusions
`P i ≤ P j` extends to a unique morphism `A ⟶ B` (Tôhoku §1.5, p. 9, the second formulation of
AB 5)). The supremum of the graphs of the `u i` in `A ⊞ B` is the graph of the extension. -/
theorem AB5.existsUnique_extension (h : AB5.{w} C) {A B : C} {ι : Type w}
    (P : ι → Subobject A) (hP : Directed (· ≤ ·) P) (hs : IsLUB (Set.range P) ⊤)
    (u : ∀ i, (P i : C) ⟶ B)
    (hu : ∀ (i j : ι) (hij : P i ≤ P j), (P i).ofLE (P j) hij ≫ u j = u i) :
    ∃! v : A ⟶ B, ∀ i, (P i).arrow ≫ v = u i := by
  have hmono : ∀ i, Mono (biprod.lift (P i).arrow (u i)) := fun i =>
    mono_of_mono_fac (biprod.lift_fst _ _)
  -- The graphs of the `u i` are a directed family of subobjects of `A ⊞ B`.
  let Γ : ι → Subobject (A ⊞ B) := fun i => Subobject.mk (biprod.lift (P i).arrow (u i))
  have hΓ : Directed (· ≤ ·) Γ := by
    intro i j
    obtain ⟨k, hik, hjk⟩ := hP i j
    refine ⟨k, Subobject.mk_le_mk_of_comm ((P i).ofLE (P k) hik) ?_,
      Subobject.mk_le_mk_of_comm ((P j).ofLE (P k) hjk) ?_⟩
    · ext <;> simp [hu]
    · ext <;> simp [hu]
  obtain ⟨G, hG⟩ := h.ab3.exists_isLUB Γ
  have hfac : ∀ i, G.Factors (biprod.lift (P i).arrow (u i)) := fun i =>
    Subobject.factors_of_le _ (hG.1 ⟨i, rfl⟩) (Subobject.mk_factors_self _)
  have ht : ∀ i, G.factorThru _ (hfac i) ≫ G.arrow ≫ biprod.fst = (P i).arrow := fun i => by
    rw [Subobject.factorThru_arrow_assoc, biprod.lift_fst]
  -- The projection of the supremum `G` of the graphs to `A` is an epimorphism.
  have hepi : Epi (G.arrow ≫ biprod.fst) := by
    refine Preadditive.epi_of_cancel_zero _ fun {Z} g hg => ?_
    refine hom_ext_of_isLUB_top P hs fun i => ?_
    rw [comp_zero, ← ht i, Category.assoc, Category.assoc, ← Category.assoc G.arrow, hg,
      comp_zero]
  -- By AB 5), the intersection of `G` and the kernel of the projection `A ⊞ B ⟶ A` is zero.
  have hbot : G ⊓ kernelSubobject (biprod.fst : A ⊞ B ⟶ A) ≤ ⊥ := by
    refine (h.isLUB_inf Γ hΓ (kernelSubobject (biprod.fst : A ⊞ B ⟶ A)) G hG).2 ?_
    rintro _ ⟨i, rfl⟩
    change Γ i ⊓ kernelSubobject (biprod.fst : A ⊞ B ⟶ A) ≤ ⊥
    generalize hQ : Γ i ⊓ kernelSubobject (biprod.fst : A ⊞ B ⟶ A) = Q
    have hQ₁ : (Γ i).Factors Q.arrow := hQ ▸ Subobject.inf_arrow_factors_left _ _
    have hQ₂ : Q.arrow ≫ biprod.fst = 0 :=
      (kernelSubobject_factors_iff _ _).1 (hQ ▸ Subobject.inf_arrow_factors_right _ _)
    obtain ⟨y, hy⟩ : ∃ y : (Q : C) ⟶ (P i : C), y ≫ biprod.lift (P i).arrow (u i) = Q.arrow :=
      (Subobject.mk_factors_iff (biprod.lift (P i).arrow (u i)) Q.arrow).1 hQ₁
    have hy0 : y = 0 := by
      rw [← cancel_mono (P i).arrow, zero_comp]
      rw [← hy, Category.assoc, biprod.lift_fst] at hQ₂
      exact hQ₂
    have hQ0 : Q.arrow = 0 := by rw [← hy, hy0, zero_comp]
    exact ((Subobject.mk_arrow Q).symm.trans (Subobject.mk_eq_bot_iff_zero.2 hQ0)).le
  have hmono' : Mono (G.arrow ≫ biprod.fst) := by
    refine Preadditive.mono_of_cancel_zero _ fun {W} x hx => ?_
    have hx' : (G ⊓ kernelSubobject (biprod.fst : A ⊞ B ⟶ A)).Factors (x ≫ G.arrow) :=
      (Subobject.inf_factors _).2 ⟨Subobject.factors_comp_arrow _,
        kernelSubobject_factors _ _ (by rw [Category.assoc]; exact hx)⟩
    have h0 : x ≫ G.arrow = 0 :=
      (Subobject.bot_factors_iff_zero _).1 (Subobject.factors_of_le _ hbot hx')
    rw [← cancel_mono G.arrow, zero_comp]
    exact h0
  -- So the projection is an isomorphism, and its inverse followed by `G ⟶ B` is the extension.
  have hiso : IsIso (G.arrow ≫ biprod.fst) := isIso_of_mono_of_epi _
  have key : ∀ i, (P i).arrow ≫ inv (G.arrow ≫ biprod.fst) ≫ G.arrow ≫ biprod.snd = u i :=
    fun i => by
      rw [← Category.assoc, (IsIso.comp_inv_eq _).2 (ht i).symm,
        Subobject.factorThru_arrow_assoc, biprod.lift_snd]
  exact ⟨inv (G.arrow ≫ biprod.fst) ≫ G.arrow ≫ biprod.snd, key, fun v' hv' =>
    hom_ext_of_isLUB_top P hs fun i => (hv' i).trans (key i).symm⟩

/-- The first formulation of AB 5), the equation `(∑ Aᵢ) ∩ B = ∑ (Aᵢ ∩ B)`, implies the second
one, the extension of the compatible families of morphisms (Tôhoku §1.5, p. 9). -/
theorem AB5.ab5Extension (h : AB5.{w} C) : AB5Extension.{w} C :=
  ⟨h.ab3, fun P hP hs u hu => h.existsUnique_extension P hP hs u hu⟩

/-! ## From the extension to the equation -/

/-- The images under a morphism `g : A ⟶ Z` of the members of a directed family of subobjects
of `A` are a directed family of subobjects of `Z`. Auxiliary to the second formulation of AB 5)
of Tôhoku §1.5. -/
theorem directed_imageSubobject_arrow_comp {A Z : C} {ι : Type*} (P : ι → Subobject A)
    (hP : Directed (· ≤ ·) P) (g : A ⟶ Z) :
    Directed (· ≤ ·) fun i => imageSubobject ((P i).arrow ≫ g) := by
  intro i j
  obtain ⟨k, hik, hjk⟩ := hP i j
  exact ⟨k, imageSubobject_le_of_comp_eq ((P i).ofLE (P k) hik) _ _ (by simp),
    imageSubobject_le_of_comp_eq ((P j).ofLE (P k) hjk) _ _ (by simp)⟩

/-- If `A` is the supremum of a family `P` of subobjects of `A` and `g : A ⟶ Z` is an
epimorphism, then `Z` is the supremum of the images under `g` of the `P i`. Auxiliary to the
second formulation of AB 5) of Tôhoku §1.5. -/
theorem isLUB_imageSubobject_arrow_comp_top {A Z : C} {ι : Type*} (P : ι → Subobject A)
    (hs : IsLUB (Set.range P) ⊤) (g : A ⟶ Z) [Epi g] :
    IsLUB (Set.range fun i => imageSubobject ((P i).arrow ≫ g)) ⊤ := by
  refine ⟨fun _ _ => le_top, fun T hT => ?_⟩
  have hq : g ≫ cokernel.π T.arrow = 0 := by
    refine hom_ext_of_isLUB_top P hs fun i => ?_
    rw [comp_zero, ← Category.assoc]
    exact (factors_iff_comp_cokernel_π_eq_zero _ _).1
      ((imageSubobject_le_iff_factors _ _).1 (hT ⟨i, rfl⟩))
  have hq' : cokernel.π T.arrow = 0 := by rwa [← cancel_epi g, comp_zero]
  exact Subobject.le_of_factors
    ((factors_iff_comp_cokernel_π_eq_zero _ _).2 (by rw [hq', comp_zero]))

omit [Abelian C] in
/-- Two morphisms into `A` that factor through a subobject `S` of `A` and have the same
composite with `g : A ⟶ Z` are equal, if the restriction `S.arrow ≫ g` of `g` to `S` is a
monomorphism. This holds in every category. Auxiliary to the second formulation of AB 5) of
Tôhoku §1.5. -/
theorem eq_of_factors_of_comp_eq {W A Z : C} (S : Subobject A) (g : A ⟶ Z)
    [Mono (S.arrow ≫ g)] {x y : W ⟶ A} (hx : S.Factors x) (hy : S.Factors y)
    (h : x ≫ g = y ≫ g) : x = y := by
  have h' : S.factorThru x hx = S.factorThru y hy := by
    rw [← cancel_mono (S.arrow ≫ g), Subobject.factorThru_arrow_assoc,
      Subobject.factorThru_arrow_assoc]
    exact h
  rw [← S.factorThru_arrow x hx, h', S.factorThru_arrow]

/-- Under the second formulation of AB 5), if `A` is the supremum of an increasing directed
family `P` of subobjects of `A`, an epimorphism `g : A ⟶ Z` whose restrictions to the `P i` are
monomorphisms is an isomorphism. The inverses of the isomorphisms from the `P i` to their images
in `Z` extend to a retraction of `g`. Auxiliary to the equivalence of the two formulations of
AB 5) of Tôhoku §1.5, p. 9. -/
theorem AB5Extension.isIso_of_mono_arrow_comp (h : AB5Extension.{w} C) {A Z : C} {ι : Type w}
    (P : ι → Subobject A) (hP : Directed (· ≤ ·) P) (hs : IsLUB (Set.range P) ⊤) (g : A ⟶ Z)
    [Epi g] (hg : ∀ i, Mono ((P i).arrow ≫ g)) : IsIso g := by
  have hiso : ∀ i, IsIso (factorThruImageSubobject ((P i).arrow ≫ g)) := fun i => by
    have : Mono (factorThruImageSubobject ((P i).arrow ≫ g)) :=
      mono_of_mono_fac (imageSubobject_arrow_comp _)
    exact isIso_of_mono_of_epi _
  -- The morphisms from the images of the `P i` back to `A`.
  let u : ∀ i, (imageSubobject ((P i).arrow ≫ g) : C) ⟶ A := fun i =>
    inv (factorThruImageSubobject ((P i).arrow ≫ g)) ≫ (P i).arrow
  have hu : ∀ i, u i ≫ g = (imageSubobject ((P i).arrow ≫ g)).arrow := fun i => by
    rw [Category.assoc, IsIso.inv_comp_eq, imageSubobject_arrow_comp]
  have hfac : ∀ i k, P i ≤ P k → (P k).Factors (u i) := fun i k hik =>
    Subobject.factors_of_factors_right _
      (Subobject.factors_of_le _ hik (Subobject.factors_self _))
  have hcompat : ∀ (i j : ι)
      (hij : imageSubobject ((P i).arrow ≫ g) ≤ imageSubobject ((P j).arrow ≫ g)),
      (imageSubobject ((P i).arrow ≫ g)).ofLE _ hij ≫ u j = u i := by
    intro i j hij
    obtain ⟨k, hik, hjk⟩ := hP i j
    refine eq_of_factors_of_comp_eq (P k) g
      (Subobject.factors_of_factors_right _ (hfac j k hjk)) (hfac i k hik) ?_
    rw [Category.assoc, hu, hu, Subobject.ofLE_arrow]
  obtain ⟨v, hv, -⟩ := h.existsUnique_extension _
    (directed_imageSubobject_arrow_comp P hP g) (isLUB_imageSubobject_arrow_comp_top P hs g)
    u hcompat
  -- The extension `v` is a retraction of `g`, by the uniqueness for the family `P`.
  have hgv : g ≫ v = 𝟙 A := by
    refine hom_ext_of_isLUB_top P hs fun i => ?_
    rw [Category.comp_id, ← Category.assoc, ← imageSubobject_arrow_comp ((P i).arrow ≫ g),
      Category.assoc, hv i, IsIso.hom_inv_id_assoc]
  have : Mono g := mono_of_mono_fac hgv
  exact isIso_of_mono_of_epi g

/-- Under the second formulation of AB 5), if `A` is the supremum of an increasing directed
family `P` of subobjects of `A`, a morphism `g : A ⟶ Z` whose restrictions to the `P i` are
monomorphisms is a monomorphism. Auxiliary to the equivalence of the two formulations of AB 5)
of Tôhoku §1.5, p. 9. -/
theorem AB5Extension.mono_of_mono_arrow_comp (h : AB5Extension.{w} C) {A Z : C} {ι : Type w}
    (P : ι → Subobject A) (hP : Directed (· ≤ ·) P) (hs : IsLUB (Set.range P) ⊤) (g : A ⟶ Z)
    (hg : ∀ i, Mono ((P i).arrow ≫ g)) : Mono g := by
  have hg' : ∀ i, Mono ((P i).arrow ≫ factorThruImage g) := fun i => by
    have : Mono (((P i).arrow ≫ factorThruImage g) ≫ image.ι g) := by
      rw [Category.assoc, image.fac]
      exact hg i
    exact mono_of_mono _ (image.ι g)
  have := h.isIso_of_mono_arrow_comp P hP hs (factorThruImage g) hg'
  rw [← image.fac g]
  infer_instance

/-- Under the second formulation of AB 5), if `A` is the supremum of an increasing directed
family `P` of subobjects of `A`, every subobject `B` of `A` is the supremum of the `P i ⊓ B`.
This is the equation of AB 5) of Tôhoku §1.5, p. 9, for a family with supremum `A`. If `T ≤ B`
contains every `P i ⊓ B`, the restrictions of `A/T ⟶ A/B` to the images of the `P i` are
monomorphisms. -/
theorem AB5Extension.isLUB_inf_of_isLUB_top (h : AB5Extension.{w} C) {A : C} {ι : Type w}
    (P : ι → Subobject A) (hP : Directed (· ≤ ·) P) (hs : IsLUB (Set.range P) ⊤)
    (B : Subobject A) : IsLUB (Set.range fun i => P i ⊓ B) B := by
  refine ⟨?_, fun T hT => ?_⟩
  · rintro _ ⟨i, rfl⟩
    exact inf_le_right
  · -- Replace the upper bound `T` by `T ⊓ B`, which is contained in `B`.
    suffices B ≤ T ⊓ B from this.trans inf_le_left
    have hPT : ∀ i, P i ⊓ B ≤ T ⊓ B := fun i => le_inf (hT ⟨i, rfl⟩) inf_le_right
    generalize hT' : T ⊓ B = T' at hPT ⊢
    have hTg : T'.arrow ≫ cokernel.π B.arrow = 0 :=
      (factors_iff_comp_cokernel_π_eq_zero _ _).1
        (Subobject.factors_of_le _ (hT' ▸ inf_le_right) (Subobject.factors_self _))
    have hg : cokernel.π T'.arrow ≫ cokernel.desc T'.arrow (cokernel.π B.arrow) hTg =
        cokernel.π B.arrow := cokernel.π_desc _ _ _
    have hepi : Epi (cokernel.desc T'.arrow (cokernel.π B.arrow) hTg) := epi_of_epi_fac hg
    -- The restriction of `A/T' ⟶ A/B` to the image of `P i` in `A/T'` is a monomorphism.
    have hmono : ∀ i, Mono ((imageSubobject ((P i).arrow ≫ cokernel.π T'.arrow)).arrow ≫
        cokernel.desc T'.arrow (cokernel.π B.arrow) hTg) := by
      intro i
      refine Preadditive.mono_of_cancel_zero _ fun {W} x hx => ?_
      obtain ⟨W', π, _, x', hπ⟩ := surjective_up_to_refinements_of_epi
        (factorThruImageSubobject ((P i).arrow ≫ cokernel.π T'.arrow)) x
      have hπ' : π ≫ x ≫ (imageSubobject ((P i).arrow ≫ cokernel.π T'.arrow)).arrow =
          (x' ≫ (P i).arrow) ≫ cokernel.π T'.arrow := by
        rw [reassoc_of% hπ, imageSubobject_arrow_comp, Category.assoc]
      have h₁ : (x' ≫ (P i).arrow) ≫ cokernel.π B.arrow = 0 := by
        rw [← hg, ← Category.assoc, ← hπ', Category.assoc, Category.assoc, hx, comp_zero]
      have h₂ : (P i ⊓ B).Factors (x' ≫ (P i).arrow) :=
        (Subobject.inf_factors _).2 ⟨Subobject.factors_comp_arrow _,
          (factors_iff_comp_cokernel_π_eq_zero _ _).2 h₁⟩
      have h₃ : (x' ≫ (P i).arrow) ≫ cokernel.π T'.arrow = 0 :=
        (factors_iff_comp_cokernel_π_eq_zero _ _).1 (Subobject.factors_of_le _ (hPT i) h₂)
      rw [← cancel_mono (imageSubobject ((P i).arrow ≫ cokernel.π T'.arrow)).arrow, zero_comp,
        ← cancel_epi π, comp_zero, hπ', h₃]
    have := h.isIso_of_mono_arrow_comp _
      (directed_imageSubobject_arrow_comp P hP (cokernel.π T'.arrow))
      (isLUB_imageSubobject_arrow_comp_top P hs (cokernel.π T'.arrow)) _ hmono
    -- So `A/T' ⟶ A/B` is a monomorphism, and `B`, the kernel of `A ⟶ A/B`, is contained in `T'`.
    refine Subobject.le_of_factors ((factors_iff_comp_cokernel_π_eq_zero _ _).2 ?_)
    rw [← cancel_mono (cokernel.desc T'.arrow (cokernel.π B.arrow) hTg), Category.assoc, hg,
      cokernel.condition, zero_comp]

/-- The second formulation of AB 5), the extension of the compatible families of morphisms,
implies the first one, the equation `(∑ Aᵢ) ∩ B = ∑ (Aᵢ ∩ B)` (Tôhoku §1.5, p. 9). A family of
subobjects of `A` with supremum `s` is treated as a family of subobjects of the object `s`. -/
theorem AB5Extension.ab5 (h : AB5Extension.{w} C) : AB5.{w} C := by
  refine ⟨h.ab3, fun {A ι} P hP B s hs => ⟨?_, fun T hT => ?_⟩⟩
  · rintro _ ⟨i, rfl⟩
    exact inf_le_inf_right B (hs.1 ⟨i, rfl⟩)
  · -- The inverse images of the `P i` in the object `s` are directed, with supremum `s`.
    have hP' : Directed (· ≤ ·) fun i => (Subobject.pullback s.arrow).obj (P i) := fun i j =>
      let ⟨k, hik, hjk⟩ := hP i j
      ⟨k, (Subobject.pullback s.arrow).monotone hik, (Subobject.pullback s.arrow).monotone hjk⟩
    have hs' : IsLUB (Set.range fun i => (Subobject.pullback s.arrow).obj (P i)) ⊤ := by
      refine ⟨fun _ _ => le_top, fun T' hT' => ?_⟩
      rw [← map_le_map_iff s.arrow, Subobject.map_top, Subobject.mk_arrow]
      refine hs.2 ?_
      rintro _ ⟨i, rfl⟩
      have := (Subobject.map s.arrow).monotone (hT' ⟨i, rfl⟩)
      rw [map_pullback_eq_inf_mk, Subobject.mk_arrow, inf_eq_left.2 (hs.1 ⟨i, rfl⟩)] at this
      exact this
    have key : (Subobject.pullback s.arrow).obj B ≤ (Subobject.pullback s.arrow).obj T := by
      refine (h.isLUB_inf_of_isLUB_top _ hP' hs' ((Subobject.pullback s.arrow).obj B)).2 ?_
      rintro _ ⟨i, rfl⟩
      change (Subobject.pullback s.arrow).obj (P i) ⊓ (Subobject.pullback s.arrow).obj B ≤ _
      rw [← Subobject.inf_pullback]
      exact (Subobject.pullback s.arrow).monotone (hT ⟨i, rfl⟩)
    have := (Subobject.map s.arrow).monotone key
    rw [map_pullback_eq_inf_mk, map_pullback_eq_inf_mk, Subobject.mk_arrow] at this
    rw [inf_comm]
    exact this.trans inf_le_left

/-! ## The equivalence -/

/-- `TOHOKU-C1S5-R04` (Tôhoku §1.5, p. 9).
The two formulations of axiom AB 5) of Tôhoku §1.5, p. 9, are equivalent: the equation
`(∑ Aᵢ) ∩ B = ∑ (Aᵢ ∩ B)` for an increasing directed family `(Aᵢ)` of subobjects of `A` and a
subobject `B` of `A` (`AB5`), and the extension to `A` of the compatible families of morphisms
`uᵢ : Aᵢ ⟶ B` from an increasing directed family of subobjects with supremum `A`, by a unique
morphism `A ⟶ B` (`AB5Extension`). Both contain AB 3), and the index types of the families are
the types of the same universe `w`. The paper states the equivalence without proof. -/
theorem ab5_iff_ab5Extension : AB5.{w} C ↔ AB5Extension.{w} C :=
  ⟨AB5.ab5Extension, AB5Extension.ab5⟩

/-! ## Axiom audit -/

/-- info: 'ProjectEpisteme.Tohoku.ab5_iff_ab5Extension' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms ab5_iff_ab5Extension

end ProjectEpisteme.Tohoku
