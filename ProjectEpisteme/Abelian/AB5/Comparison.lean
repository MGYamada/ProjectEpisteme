/-
Copyright (c) 2026 Masahiko G. Yamada. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.Basic
public import ProjectEpisteme.Abelian.AB5.DirectedColimit

import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.Colim
import Mathlib.CategoryTheory.Abelian.Refinements
import Mathlib.CategoryTheory.Limits.FunctorCategory.EpiMono
import Mathlib.CategoryTheory.Presentable.Directed

/-!
# AB 4) and AB 5) of the Tôhoku paper and mathlib's `AB4OfSize` and `AB5OfSize`

Library layer of the Abelian track: the bridge between the axioms of the source and the classes
of mathlib.

Source: A. Grothendieck, "Sur quelques points d'algèbre homologique", Tôhoku Math. J. 9 (1957),
§1.5, read in M. Barr's English translation, pp. 8–9.

The paper states AB 4) for direct sums of monomorphisms and AB 5) in the ordered set of
subobjects of an object (`Tohoku.AB4`, `Tohoku.AB5` in
`ProjectEpisteme/Abelian/AB5/Axioms.lean`). mathlib states them as exactness of colimit
functors: `CategoryTheory.AB4OfSize.{w} C` says that the coproduct functors indexed by the types
of `Type w` preserve finite limits, and `CategoryTheory.AB5OfSize.{w, w} C` says that the
colimit functors over the filtered categories with objects and morphisms in `Type w` preserve
finite limits. In an abelian category with AB 3) the two forms of each axiom are equivalent.

## Main declarations

* `Tohoku.AB5.hasFilteredColimitsOfSize`, `Tohoku.AB5.ab5OfSize`: AB 5) of the paper implies
  mathlib's `HasFilteredColimitsOfSize.{w, w} C` and `AB5OfSize.{w, w} C`.
* `Tohoku.ab5_of_ab5OfSize`, `Tohoku.ab5_iff_ab5OfSize`: the converse and the equivalence.
* `Tohoku.ab4_iff_ab4OfSize`: AB 4) of the paper is equivalent to mathlib's `AB4OfSize.{w} C`.
* `Tohoku.AB5.ab4`: AB 5) implies AB 4) (§1.5, p. 9).

## The proofs

From the paper's AB 5) to mathlib's: Proposition 1.8.1 gives exactness of the colimits over
directed preorders (`Tohoku.AB5.hasExactColimitsOfShape`), every small filtered category `J`
receives a final functor from a directed partial order
(`CategoryTheory.IsFiltered.exists_directed`), and exactness passes along a final functor
(`CategoryTheory.hasExactColimitsOfShape_of_final`).

From mathlib's AB 5) to the paper's: a directed family `P : ι → Subobject A` is an inductive
system over `ι` with the preorder `i ≤ j ↔ P i ≤ P j`. The image of its colimit in `A` is the
supremum `s` of the family, and the colimit functor preserves the kernel of the morphism of
inductive systems `P i ⟶ A ⟶ A/B`. So every morphism to the colimit which becomes zero in `A/B`
comes, after an epimorphism, from the colimit of the kernels, whose image in `A` is contained
in every upper bound of the `P i ⊓ B`.

## Size, choice and computability

`C : Type u` has its morphisms in `Type v`; `w` is the universe of the index types. Every
declaration is a proposition. `CategoryTheory.IsFiltered.exists_directed` and the chosen
colimits use `Classical.choice`, and the proof of `Tohoku.ab5_of_ab5OfSize` treats the empty
family apart by a classical case distinction.
-/

@[expose] public section

namespace ProjectEpisteme.Tohoku

open CategoryTheory Limits

universe w v u

variable {C : Type u} [Category.{v} C] [Abelian C]

/-- An abelian category with AB 5) of Tôhoku §1.5, p. 9, has the colimits of the filtered
categories with objects and morphisms in `Type w`. They exist under AB 3) already
(`hasColimitsOfSize_of_ab3`). -/
theorem AB5.hasFilteredColimitsOfSize (h : AB5.{w} C) : HasFilteredColimitsOfSize.{w, w} C :=
  have := hasColimitsOfSize_of_ab3 h.ab3
  inferInstance

/-- AB 5) of Tôhoku §1.5, p. 9, the lattice form, implies mathlib's `AB5OfSize.{w, w} C`: the
colimits of the filtered categories with objects and morphisms in `Type w` are exact.
Proposition 1.8.1 of the paper gives exactness over directed preorders
(`AB5.hasExactColimitsOfShape`), and every small filtered category receives a final functor
from a directed partial order (`CategoryTheory.IsFiltered.exists_directed`). -/
theorem AB5.ab5OfSize (h : AB5.{w} C) :
    haveI := h.hasFilteredColimitsOfSize
    AB5OfSize.{w, w} C := by
  have := h.hasFilteredColimitsOfSize
  have := hasColimitsOfSize_of_ab3 h.ab3
  refine ⟨fun J _ _ => ?_⟩
  obtain ⟨α, _, _, _, F, _⟩ := IsFiltered.exists_directed J
  have := h.hasExactColimitsOfShape α
  exact hasExactColimitsOfShape_of_final C F

attribute [local instance] IsFiltered.isConnected in
/-- If the colimits over a nonempty directed preorder `ι` are exact, `s` is the supremum of an
increasing family `P` of subobjects of `A` indexed by `ι`, and every `P i ⊓ B` is contained in
`T`, then `s ⊓ B` is contained in `T`. This is the inequality `(∑ P i) ∩ B ≤ ∑ (P i ∩ B)` of
AB 5) in Tôhoku §1.5, p. 9. -/
theorem inf_le_of_hasExactColimitsOfShape {A : C} {ι : Type w} [Preorder ι] [IsDirectedOrder ι]
    [Nonempty ι] [HasColimitsOfShape ι C] [HasExactColimitsOfShape ι C] {P : ι → Subobject A}
    (hP : Monotone P) (B s T : Subobject A) (hs : IsLUB (Set.range P) s)
    (hT : ∀ i, P i ⊓ B ≤ T) : s ⊓ B ≤ T := by
  let D : ι ⥤ C := hP.functor ⋙ Subobject.underlying
  let β : D ⟶ (Functor.const ι).obj (cokernel B.arrow) :=
    { app := fun i => (P i).arrow ≫ cokernel.π B.arrow
      naturality := fun i j f => by simp [D] }
  let φ : colimit D ⟶ A := colimit.desc D
    { pt := A
      ι :=
        { app := fun i => (P i).arrow
          naturality := fun i j f => by simp [D] } }
  have hφ : ∀ i, colimit.ι D i ≫ φ = (P i).arrow := fun i => colimit.ι_desc _ _
  have hsφ : s = imageSubobject φ := by
    refine hs.unique ?_
    have h := isLUB_imageSubobject_ι_comp (colimit.isColimit D) φ
    have hP' : (fun i => imageSubobject ((colimit.cocone D).ι.app i ≫ φ)) = P := by
      funext i
      change imageSubobject (colimit.ι D i ≫ φ) = P i
      simp only [hφ i]
      rw [imageSubobject_mono, Subobject.mk_arrow]
    rwa [hP'] at h
  have hex := colim.exact_mapShortComplex (ShortComplex.exact_kernel β)
    (colimit.isColimit (kernel β)) (colimit.isColimit D)
    (isColimitConstCocone ι (cokernel B.arrow)) (colimMap (kernel.ι β))
    (φ ≫ cokernel.π B.arrow) (fun j => ι_colimMap _ _) (fun j => by simp [reassoc_of% hφ, β])
  have hκ : colimMap (kernel.ι β) ≫ φ ≫ cokernel.π T.arrow = 0 := by
    ext j
    rw [ι_colimMap_assoc, reassoc_of% hφ, comp_zero, ← Category.assoc]
    refine (factors_iff_comp_cokernel_π_eq_zero T _).1 (Subobject.factors_of_le _ (hT j)
      ((Subobject.inf_factors _).2 ⟨Subobject.factors_comp_arrow _,
        (factors_iff_comp_cokernel_π_eq_zero B _).2 ?_⟩))
    rw [Category.assoc]
    exact NatTrans.congr_app (kernel.condition β) j
  obtain ⟨e, _, he⟩ : ∃ e : colimit D ⟶ (s : C), Epi e ∧ e ≫ s.arrow = φ := by
    subst hsφ
    exact ⟨factorThruImageSubobject φ, inferInstance, imageSubobject_arrow_comp φ⟩
  have hx₁ : s.Factors (s ⊓ B).arrow := Subobject.inf_arrow_factors_left _ _
  have hx₂ : (s ⊓ B).arrow ≫ cokernel.π B.arrow = 0 :=
    (factors_iff_comp_cokernel_π_eq_zero B _).1 (Subobject.inf_arrow_factors_right _ _)
  obtain ⟨X₁, π₁, _, y, hy⟩ :=
    surjective_up_to_refinements_of_epi e (s.factorThru _ hx₁)
  have hy' : π₁ ≫ (s ⊓ B).arrow = y ≫ φ := by
    rw [← he, ← reassoc_of% hy, Subobject.factorThru_arrow]
  obtain ⟨X₂, π₂, _, z, hz⟩ := hex.exact_up_to_refinements y (by
    change y ≫ φ ≫ cokernel.π B.arrow = 0
    rw [← reassoc_of% hy', hx₂, comp_zero])
  change X₂ ⟶ colimit (kernel β) at z
  change π₂ ≫ y = z ≫ colimMap (kernel.ι β) at hz
  refine Subobject.le_of_factors ((factors_iff_comp_cokernel_π_eq_zero T _).2 ?_)
  rw [← cancel_epi π₁, ← cancel_epi π₂, comp_zero, comp_zero, reassoc_of% hy', reassoc_of% hz,
    hκ, comp_zero]

/-- mathlib's `AB5OfSize.{w, w} C`, exactness of the colimits of the filtered categories with
objects and morphisms in `Type w`, implies AB 5) of Tôhoku §1.5, p. 9, in an abelian category
with AB 3). -/
theorem ab5_of_ab5OfSize [HasCoproducts.{w} C] [HasFilteredColimitsOfSize.{w, w} C]
    [AB5OfSize.{w, w} C] : AB5.{w} C := by
  refine ⟨inferInstance, fun {A ι} P hP B s hs => ⟨?_, fun T hT => ?_⟩⟩
  · rintro _ ⟨i, rfl⟩
    exact inf_le_inf_right B (hs.1 ⟨i, rfl⟩)
  · rcases isEmpty_or_nonempty ι with hι | hι
    · have hbot : s ≤ ⊥ := hs.2 (by rintro _ ⟨i, rfl⟩; exact isEmptyElim i)
      exact inf_le_left.trans (hbot.trans bot_le)
    · let _ : Preorder ι := Preorder.lift P
      have : IsDirectedOrder ι := ⟨hP⟩
      exact inf_le_of_hasExactColimitsOfShape (P := P) (fun _ _ hij => hij) B s T hs
        fun i => hT ⟨i, rfl⟩

/-- In an abelian category with AB 3), AB 5) of Tôhoku §1.5, p. 9, is equivalent to mathlib's
`AB5OfSize.{w, w} C`: the colimits of the filtered categories with objects and morphisms in
`Type w` are exact. -/
theorem ab5_iff_ab5OfSize [HasCoproducts.{w} C] [HasFilteredColimitsOfSize.{w, w} C] :
    AB5.{w} C ↔ AB5OfSize.{w, w} C :=
  ⟨fun h => h.ab5OfSize, fun _ => ab5_of_ab5OfSize⟩

/-- In an abelian category with AB 3), AB 4) of Tôhoku §1.5, p. 8, is equivalent to mathlib's
`AB4OfSize.{w} C`: the coproduct functors indexed by the types of `Type w` are exact. -/
theorem ab4_iff_ab4OfSize [HasCoproducts.{w} C] : AB4.{w} C ↔ AB4OfSize.{w} C := by
  constructor
  · intro h
    refine ⟨fun α => ?_⟩
    have : (MorphismProperty.monomorphisms C).IsStableUnderCoproductsOfShape α :=
      .mk _ α fun X₁ X₂ _ _ f hf => h.mono_sigmaMap f hf
    have : (colim : (Discrete α ⥤ C) ⥤ C).PreservesMonomorphisms :=
      ⟨fun φ _ => MorphismProperty.colimMap φ fun j => inferInstanceAs (Mono (φ.app j))⟩
    exact hasExactColimitsOfShape_of_preservesMono C (Discrete α)
  · intro h
    exact ⟨inferInstance, fun f _ => inferInstance⟩

/-- `TOHOKU-C1S5-R03` (Tôhoku §1.5, p. 9).
AB 5) implies AB 4) (Tôhoku §1.5, p. 9: "the following axiom is strictly stronger than
AB 4)"; the strictness is not stated here). The proof is mathlib's
`CategoryTheory.AB4.of_AB5`. -/
theorem AB5.ab4 (h : AB5.{w} C) : AB4.{w} C := by
  have : HasCoproducts.{w} C := h.ab3
  have := h.hasFilteredColimitsOfSize
  have := h.ab5OfSize
  have : HasFiniteBiproducts C := HasFiniteBiproducts.of_hasFiniteProducts
  exact ab4_iff_ab4OfSize.2 (AB4.of_AB5 C)

end ProjectEpisteme.Tohoku
