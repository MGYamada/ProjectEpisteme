/-
Copyright (c) 2026 Masahiko G. Yamada. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import ProjectEpisteme.Abelian.AB5.Subobject

/-!
# The axioms AB 3), AB 4) and AB 5) as the Tôhoku paper states them

Library layer of the Abelian track.

Source: A. Grothendieck, "Sur quelques points d'algèbre homologique", Tôhoku Math. J. 9 (1957),
§1.5, read in M. Barr's English translation, pp. 8–9.

The paper states three axioms on an abelian category `C`, in order of increasing strength.

* AB 3): every family of objects has a direct sum.
* AB 4): AB 3) holds and a direct sum of a family of monomorphisms is a monomorphism.
* AB 5): AB 3) holds, and for an increasing directed family `(Aᵢ)` of subobjects of `A` and a
  subobject `B` of `A`, `(∑ Aᵢ) ∩ B = ∑ (Aᵢ ∩ B)`, where `∑` is the supremum and `∩` the
  infimum of subobjects.

mathlib states AB 4) and AB 5) as exactness of colimit functors
(`CategoryTheory.AB4OfSize`, `CategoryTheory.AB5OfSize`). This file states the axioms as the
paper does, in the ordered set `Subobject A`. The comparison with mathlib's classes is in
`ProjectEpisteme/Abelian/AB5/Comparison.lean`.

## Main declarations

* `Tohoku.AB3`, `Tohoku.AB4`, `Tohoku.AB5`: the three axioms, as propositions on `C`.
* `Tohoku.subobjectSup`, `Tohoku.isLUB_subobjectSup`, `Tohoku.AB3.exists_isLUB`: under AB 3)
  every family of subobjects of `A` has a supremum, the image of the direct sum (the remark
  after AB 3), p. 8).
* `Tohoku.ab5_iff`: AB 5) as the equation `subobjectSup P ⊓ B = subobjectSup fun i => P i ⊓ B`.
* `Tohoku.AB5.isLUB_pullback`, `Tohoku.AB5.isLUB_pullback_of_nonempty`: under AB 5) the inverse
  image under a morphism commutes with the supremum of an increasing directed family of
  subobjects (used in the proof of Theorem 1.10.1, p. 17).

## The family of AB 5)

The paper's increasing directed family of subobjects is a family `P : ι → Subobject A` with
mathlib's `Directed (· ≤ ·) P`: any two members are contained in a third. A monotone family
indexed by a directed preorder is such a family (`Monotone.directed_le`), and a family with
`Directed (· ≤ ·) P` is monotone for the preorder `i ≤ j ↔ P i ≤ P j` on `ι`, which is directed.
The empty family is allowed; for it both sides of the equation are the zero subobject.

## Size, choice and computability

`C : Type u` has its morphisms in `Type v`. The universe `w` of `AB3.{w} C`, `AB4.{w} C` and
`AB5.{w} C` is the universe of the index types `ι : Type w` of the families: the paper's index
sets. For the category of modules over a ring `R : Type u` the three universes are `u + 1`,
`u` and `u`.

`subobjectSup` is noncomputable: it is the image of a morphism from mathlib's chosen coproduct.
The statements depend on `Classical.choice` through mathlib's chosen limits, colimits and
representatives of subobjects.
-/

@[expose] public section

namespace ProjectEpisteme.Tohoku

open CategoryTheory Limits

universe w v u

variable (C : Type u) [Category.{v} C] [Abelian C]

/-- Axiom AB 3) of Tôhoku §1.5, p. 8: every family of objects of `C` has a direct sum. The
families are indexed by the types `ι : Type w`, so that `w` is the universe of the index sets
of the paper. This is mathlib's `HasCoproducts.{w} C`. -/
@[pp_with_univ]
abbrev AB3 : Prop :=
  HasCoproducts.{w} C

variable {C} in
/-- The supremum of a family `P` of subobjects of `A` which has a direct sum: the image of the
morphism `∐ P ⟶ A` whose components are the inclusions, as in the remark after AB 3) in Tôhoku
§1.5, p. 8. -/
noncomputable def subobjectSup {A : C} {ι : Type w} (P : ι → Subobject A)
    [HasCoproduct fun i => (P i : C)] : Subobject A :=
  imageSubobject (Sigma.desc fun i => (P i).arrow)

variable {C} in
/-- `TOHOKU-C1S5-R01` (Tôhoku §1.5, p. 8).
The subobject `subobjectSup P` is the least upper bound of the family `P` of subobjects of
`A` (Tôhoku §1.5, the remark after AB 3), p. 8). -/
theorem isLUB_subobjectSup {A : C} {ι : Type w} (P : ι → Subobject A)
    [HasCoproduct fun i => (P i : C)] : IsLUB (Set.range P) (subobjectSup P) := by
  have h := isLUB_imageSubobject_sigmaDesc fun i => (P i).arrow
  have hP : (fun i => imageSubobject (P i).arrow) = P := by
    funext i
    rw [imageSubobject_mono, Subobject.mk_arrow]
  rwa [hP] at h

variable {C} in
/-- AB 3) implies that every family of subobjects of an object `A` has a supremum (Tôhoku §1.5,
the remark after AB 3), p. 8). -/
theorem AB3.exists_isLUB (h : AB3.{w} C) {A : C} {ι : Type w} (P : ι → Subobject A) :
    ∃ s : Subobject A, IsLUB (Set.range P) s :=
  haveI : HasCoproducts.{w} C := h
  ⟨subobjectSup P, isLUB_subobjectSup P⟩

/-- `TOHOKU-C1S5-D02` (Tôhoku §1.5, p. 8).
Axiom AB 4) of Tôhoku §1.5, p. 8: AB 3) holds and a direct sum of a family of monomorphisms
is a monomorphism. -/
@[pp_with_univ]
structure AB4 : Prop where
  /-- Axiom AB 3) holds. -/
  ab3 : AB3.{w} C
  /-- The direct sum of a family of monomorphisms is a monomorphism. -/
  mono_sigmaMap : ∀ {ι : Type w} {X Y : ι → C} (f : ∀ i, X i ⟶ Y i),
    (∀ i, Mono (f i)) → Mono (Limits.Sigma.map f)

/-- `TOHOKU-C1S5-D03` (Tôhoku §1.5, p. 9).
Axiom AB 5) of Tôhoku §1.5, p. 9: AB 3) holds, and if `(Aᵢ)` is an increasing directed
family of subobjects of `A` and `B` is a subobject of `A`, then `(∑ Aᵢ) ∩ B = ∑ (Aᵢ ∩ B)`.

The paper writes `∑ Aᵢ` for the supremum of the `Aᵢ` and `P ∩ Q` for the infimum of `P` and
`Q`. Here the family is `P : ι → Subobject A` with `Directed (· ≤ ·) P`, the infimum is `⊓`, and
the equation says that whenever `s` is the supremum of the `P i`, the subobject `s ⊓ B` is the
supremum of the `P i ⊓ B`. Under AB 3) both suprema exist (`isLUB_subobjectSup`), and
`ab5_iff` states the axiom as an equation between them. -/
@[pp_with_univ]
structure AB5 : Prop where
  /-- Axiom AB 3) holds. -/
  ab3 : AB3.{w} C
  /-- If `s` is the supremum of a directed family `P` of subobjects of `A`, then `s ⊓ B` is the
  supremum of the family `P i ⊓ B`. -/
  isLUB_inf : ∀ {A : C} {ι : Type w} (P : ι → Subobject A), Directed (· ≤ ·) P →
    ∀ (B s : Subobject A), IsLUB (Set.range P) s → IsLUB (Set.range fun i => P i ⊓ B) (s ⊓ B)

variable {C}

/-- Axiom AB 5) as an equation between the suprema that AB 3) provides: for an increasing
directed family `P` of subobjects of `A` and a subobject `B` of `A`,
`(∑ P i) ∩ B = ∑ (P i ∩ B)` (Tôhoku §1.5, AB 5), p. 9). -/
theorem ab5_iff [HasCoproducts.{w} C] :
    AB5.{w} C ↔ ∀ {A : C} {ι : Type w} (P : ι → Subobject A), Directed (· ≤ ·) P →
      ∀ B : Subobject A, subobjectSup P ⊓ B = subobjectSup fun i => P i ⊓ B := by
  constructor
  · intro h A ι P hP B
    exact (h.isLUB_inf P hP B _ (isLUB_subobjectSup P)).unique (isLUB_subobjectSup _)
  · intro h
    refine ⟨inferInstance, fun {A ι} P hP B s hs => ?_⟩
    rw [hs.unique (isLUB_subobjectSup P), h P hP B]
    exact isLUB_subobjectSup _

/-- Under AB 5), the inverse image under a monomorphism `m : X ⟶ Y` commutes with the supremum
of an increasing directed family of subobjects of `Y`. With `X` a subobject of `Y`, this is
AB 5) of Tôhoku §1.5, p. 9, read in the ordered set of subobjects of `X`. -/
theorem AB5.isLUB_pullback (h : AB5.{w} C) {X Y : C} (m : X ⟶ Y) [Mono m] {ι : Type w}
    (P : ι → Subobject Y) (hP : Directed (· ≤ ·) P) (s : Subobject Y)
    (hs : IsLUB (Set.range P) s) :
    IsLUB (Set.range fun i => (Subobject.pullback m).obj (P i))
      ((Subobject.pullback m).obj s) := by
  constructor
  · rintro _ ⟨i, rfl⟩
    exact (Subobject.pullback m).monotone (hs.1 ⟨i, rfl⟩)
  · intro T hT
    rw [← map_le_map_iff m, map_pullback_eq_inf_mk]
    refine (h.isLUB_inf P hP (Subobject.mk m) s hs).2 ?_
    rintro _ ⟨i, rfl⟩
    change P i ⊓ Subobject.mk m ≤ _
    rw [← map_pullback_eq_inf_mk]
    exact (Subobject.map m).monotone (hT ⟨i, rfl⟩)

/-- Under AB 5), the inverse image under a morphism `f : X ⟶ Y` commutes with the supremum of a
nonempty increasing directed family of subobjects of `Y`: `f⁻¹(∑ P i) = ∑ f⁻¹(P i)`. The paper
uses this in the proof of Theorem 1.10.1 (Tôhoku §1.10, p. 17: "by virtue of AB 5)"). The family
is nonempty: the inverse image of the supremum `0` of the empty family is the kernel of `f`. -/
theorem AB5.isLUB_pullback_of_nonempty (h : AB5.{w} C) {X Y : C} (f : X ⟶ Y) {ι : Type w}
    [Nonempty ι] (P : ι → Subobject Y) (hP : Directed (· ≤ ·) P) (s : Subobject Y)
    (hs : IsLUB (Set.range P) s) :
    IsLUB (Set.range fun i => (Subobject.pullback f).obj (P i))
      ((Subobject.pullback f).obj s) := by
  have key := isLUB_pullback_of_epi (factorThruImage f) _ _
    (h.isLUB_pullback (image.ι f) P hP s hs)
  simpa only [← Subobject.pullback_comp, image.fac] using key

end ProjectEpisteme.Tohoku
