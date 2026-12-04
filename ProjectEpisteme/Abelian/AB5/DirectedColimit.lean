/-
Copyright (c) 2026 Masahiko G. Yamada. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.Basic
public import ProjectEpisteme.Abelian.AB5.Axioms

import Mathlib.CategoryTheory.Abelian.Refinements
import Mathlib.CategoryTheory.Adjunction.Additive
import Mathlib.CategoryTheory.Limits.FunctorCategory.EpiMono

/-!
# Inductive limits over directed preorders: Proposition 1.8.1 of the Tôhoku paper

Library layer of the Abelian track.

Source: A. Grothendieck, "Sur quelques points d'algèbre homologique", Tôhoku Math. J. 9 (1957),
§1.8, Proposition 1.8.1, read in M. Barr's English translation, p. 13.

The proposition has three parts. Let `C` be an abelian category and `I` an increasing filtered
preordered set.

1. If `C` satisfies AB 3), every inductive system over `I` with values in `C` has an inductive
   limit, and the inductive limit is a right exact additive functor.
2. If `C` satisfies AB 5), this functor is exact.
3. If `C` satisfies AB 5), the kernel of the canonical morphism `uᵢ : Aᵢ ⟶ lim A` is the
   supremum of the kernels of the transition morphisms `Aᵢ ⟶ Aⱼ` for `j ≥ i`; in particular the
   `uᵢ` are injective if the transition morphisms are.

An inductive system over `I` is a functor `F : J ⥤ C` from a preorder `J : Type w` with mathlib's
category structure, in which there is a morphism `i ⟶ j` exactly when `i ≤ j`. The paper's
transition morphism `u_{ji} : Aᵢ ⟶ Aⱼ`, `i ≤ j`, is `F.map (homOfLE h)` for `h : i ≤ j`, and the
canonical morphism `uᵢ` is `c.ι.app i` for a colimit cocone `c` of `F`. The paper's filtered
preordered set is a preorder with `IsDirectedOrder J`: any two elements have an upper bound.

## Main declarations

* `Tohoku.hasColimitsOfSize_of_ab3`, `Tohoku.preservesFiniteColimits_colim`,
  `Tohoku.additive_colim`: part 1, for every shape `J` with objects and morphisms in `Type w`.
* `Tohoku.AB5.isLUB_kernelSubobject_ι`, `Tohoku.AB5.mono_ι_app`: part 3.
* `Tohoku.AB5.mono_of_isColimit`, `Tohoku.AB5.preservesMonomorphisms_colim`,
  `Tohoku.AB5.hasExactColimitsOfShape`, `Tohoku.AB5.shortExact_map_colim`: part 2. mathlib's
  `HasExactColimitsOfShape J C` says that `colim : (J ⥤ C) ⥤ C` preserves finite limits.

## The proof

The paper leaves the proof to the reader; the translator's note on p. 13 replaces the paper's
construction of the inductive limit by the coequalizer of two morphisms between direct sums.
The proof here uses AB 5) in the lattice form of the paper, three times.

Let `S = ∐ F.obj` with injections `vⱼ`, and let `π : S ⟶ L` be the morphism to the inductive
limit. The kernel of `π` is the supremum of the directed family
`relations F k = ∑_{j ≤ l ≤ k} Im (vⱼ - u_{lj} ≫ v_l)` (`DirectedSystem.isLUB_relations`), and
`relations F k` is contained in the kernel of the morphism `toObj F k : S ⟶ F.obj k` whose
components are the `u_{kj}`, `j ≤ k`, and zero elsewhere. Since `vᵢ ≫ toObj F k = u_{ki}`,
AB 5) for the subobject `vᵢ` of `S` gives part 3. For part 2 it is enough that the limit of a
morphism `α` with monic components is monic. Its kernel `K` is the supremum of the
`K ⊓ Im uᵢ`, by AB 5) applied to the family `Im uᵢ` whose supremum is `L`. Each `K ⊓ Im uᵢ` is
zero: by part 3 for the target and AB 5) for the subobject `αᵢ`, the kernel of
`αᵢ ≫ uᵢ` is the supremum of the kernels of the `u_{ki}` of the source, which `uᵢ` kills.

## Size, choice and computability

`C : Type u` has its morphisms in `Type v`, and the index preorder is `J : Type w`, where `w` is
the universe of AB 3) and AB 5). `DirectedSystem.relation`, `DirectedSystem.relations` and
`DirectedSystem.toObj` are noncomputable: they use mathlib's chosen coproducts and images, and
`toObj` decides `j ≤ k` classically. The statements depend on `Classical.choice`.
-/

@[expose] public section

namespace ProjectEpisteme.Tohoku

open CategoryTheory Limits

universe w v u

variable {C : Type u} [Category.{v} C] [Abelian C]

/-- Proposition 1.8.1 of Tôhoku §1.8, p. 13, existence: an abelian category with AB 3) has the
inductive limit of every inductive system indexed by a preordered set of the universe `w`, and
more generally every colimit of a diagram whose shape is a category with objects and morphisms
in `Type w`. The translator's note on p. 13 gives the construction: a colimit is a coequalizer
of two morphisms between direct sums. -/
theorem hasColimitsOfSize_of_ab3 (h : AB3.{w} C) : HasColimitsOfSize.{w, w} C :=
  haveI : HasCoproducts.{w} C := h
  has_colimits_of_hasCoequalizers_and_coproducts

/-- Proposition 1.8.1 of Tôhoku §1.8, p. 13, right exactness: under AB 3) the inductive limit
functor on the diagrams of a shape `J` with objects and morphisms in `Type w` preserves finite
colimits. It preserves all colimits, as a left adjoint of the constant diagram functor. -/
theorem preservesFiniteColimits_colim (h : AB3.{w} C) (J : Type w) [Category.{w} J] :
    haveI := hasColimitsOfSize_of_ab3 h
    PreservesFiniteColimits (colim : (J ⥤ C) ⥤ C) :=
  haveI := hasColimitsOfSize_of_ab3 h
  inferInstance

/-- Proposition 1.8.1 of Tôhoku §1.8, p. 13, additivity: under AB 3) the inductive limit functor
on the diagrams of a shape `J` with objects and morphisms in `Type w` is additive. -/
theorem additive_colim (h : AB3.{w} C) (J : Type w) [Category.{w} J] :
    haveI := hasColimitsOfSize_of_ab3 h
    (colim : (J ⥤ C) ⥤ C).Additive :=
  haveI := hasColimitsOfSize_of_ab3 h
  haveI : (Functor.const J : C ⥤ J ⥤ C).Additive := ⟨by intros; ext; simp⟩
  colimConstAdj.left_adjoint_additive

namespace DirectedSystem

section

variable {J : Type w} [Preorder J] (F : J ⥤ C)

/-- The kernels of the transition morphisms `F.obj i ⟶ F.obj k` increase with `k`. Auxiliary to
Proposition 1.8.1 of Tôhoku §1.8. -/
theorem kernelSubobject_map_le {i k k' : J} (h : i ≤ k) (h' : k ≤ k') :
    kernelSubobject (F.map (homOfLE h)) ≤ kernelSubobject (F.map (homOfLE (h.trans h'))) :=
  kernelSubobject_le_of_comp_eq _ (F.map (homOfLE h')) _ (by rw [← F.map_comp, homOfLE_comp])

/-- The kernel of a transition morphism `F.obj i ⟶ F.obj k` is contained in the kernel of the
morphism from `F.obj i` to the point of a cocone. This is the easy inequality of the kernel
formula of Proposition 1.8.1 of Tôhoku §1.8, p. 13. -/
theorem kernelSubobject_map_le_ι (c : Cocone F) {i k : J} (h : i ≤ k) :
    kernelSubobject (F.map (homOfLE h)) ≤ kernelSubobject (c.ι.app i) :=
  kernelSubobject_le_of_comp_eq _ (c.ι.app k) _ (c.w _)

/-- Over a directed preorder, the kernels of the transition morphisms `F.obj i ⟶ F.obj k`,
`i ≤ k`, form a directed family of subobjects of `F.obj i`. Auxiliary to Proposition 1.8.1 of
Tôhoku §1.8. -/
theorem directed_kernelSubobject_map [IsDirectedOrder J] (i : J) :
    Directed (· ≤ ·) fun k : { k : J // i ≤ k } => kernelSubobject (F.map (homOfLE k.2)) := by
  rintro ⟨k₁, h₁⟩ ⟨k₂, h₂⟩
  obtain ⟨k, hk₁, hk₂⟩ := exists_ge_ge k₁ k₂
  exact ⟨⟨k, h₁.trans hk₁⟩, kernelSubobject_map_le F h₁ hk₁, kernelSubobject_map_le F h₂ hk₂⟩

/-- The images of the morphisms from the `F.obj j` to the point of a cocone increase with `j`.
Auxiliary to Proposition 1.8.1 of Tôhoku §1.8. -/
theorem monotone_imageSubobject_ι (c : Cocone F) :
    Monotone fun j => imageSubobject (c.ι.app j) := fun _ _ h =>
  imageSubobject_le_of_comp_eq (F.map (homOfLE h)) _ _ (c.w _)

end

variable [HasCoproducts.{w} C] {J : Type w} [Preorder J] (F : J ⥤ C)

/-- For `j ≤ l`, the difference of the injection of `F.obj j` into the direct sum `∐ F.obj` and
of the transition morphism `F.obj j ⟶ F.obj l` followed by the injection of `F.obj l`. The
inductive limit of `F` is the quotient of the direct sum by the images of these morphisms
(Tôhoku §1.8, proof of Proposition 1.8.1, p. 13). -/
noncomputable def relation (j l : J) (h : j ≤ l) : F.obj j ⟶ ∐ F.obj :=
  Sigma.ι F.obj j - F.map (homOfLE h) ≫ Sigma.ι F.obj l

/-- The subobject of the direct sum `∐ F.obj` generated by the images of the morphisms
`relation F j l` with `j ≤ l ≤ k`. Auxiliary to Proposition 1.8.1 of Tôhoku §1.8. -/
noncomputable def relations (k : J) : Subobject (∐ F.obj) :=
  imageSubobject
    (Sigma.desc fun p : { p : J × J // p.1 ≤ p.2 ∧ p.2 ≤ k } => relation F p.1.1 p.1.2 p.2.1)

open Classical in
/-- The morphism from the direct sum `∐ F.obj` to `F.obj k` whose component at `j` is the
transition morphism `F.obj j ⟶ F.obj k` if `j ≤ k`, and zero otherwise. Auxiliary to
Proposition 1.8.1 of Tôhoku §1.8. -/
noncomputable def toObj (k : J) : ∐ F.obj ⟶ F.obj k :=
  Sigma.desc fun j => if h : j ≤ k then F.map (homOfLE h) else 0

/-- The component of `toObj F k` at `j ≤ k` is the transition morphism `F.obj j ⟶ F.obj k`.
Auxiliary to Proposition 1.8.1 of Tôhoku §1.8. -/
@[reassoc]
theorem ι_toObj {j k : J} (h : j ≤ k) : Sigma.ι F.obj j ≫ toObj F k = F.map (homOfLE h) := by
  simp [toObj, h]

/-- The morphism `toObj F k` vanishes on the relations between indices below `k`. Auxiliary to
Proposition 1.8.1 of Tôhoku §1.8. -/
@[reassoc]
theorem relation_toObj {j l k : J} (h : j ≤ l) (h' : l ≤ k) :
    relation F j l h ≫ toObj F k = 0 := by
  rw [relation, Preadditive.sub_comp, Category.assoc, ι_toObj F (h.trans h'), ι_toObj F h',
    ← F.map_comp, homOfLE_comp, sub_self]

/-- The injections into the direct sum of the objects of an inductive system are
monomorphisms. Auxiliary to Proposition 1.8.1 of Tôhoku §1.8. -/
theorem mono_sigma_ι (i : J) : Mono (Sigma.ι F.obj i) :=
  mono_of_mono_fac (h := 𝟙 _) ((ι_toObj F le_rfl).trans (F.map_id i))

/-- The subobject `relations F k` is contained in `s` if and only if the morphisms
`relation F j l` with `j ≤ l ≤ k` factor through `s`. Auxiliary to Proposition 1.8.1 of Tôhoku
§1.8. -/
theorem relations_le_iff (k : J) (s : Subobject (∐ F.obj)) :
    relations F k ≤ s ↔ ∀ (j l : J) (h : j ≤ l), l ≤ k → s.Factors (relation F j l h) := by
  rw [relations, isLUB_le_iff (isLUB_imageSubobject_sigmaDesc _)]
  constructor
  · intro hs j l h h'
    exact (imageSubobject_le_iff_factors _ _).1 (hs ⟨⟨⟨j, l⟩, h, h'⟩, rfl⟩)
  · rintro hs _ ⟨p, rfl⟩
    exact (imageSubobject_le_iff_factors _ _).2 (hs _ _ _ p.2.2)

/-- The subobjects `relations F k` increase with `k`. Auxiliary to Proposition 1.8.1 of Tôhoku
§1.8. -/
theorem monotone_relations : Monotone (relations F) := by
  intro k k' hk
  rw [relations_le_iff]
  intro j l h h'
  exact (relations_le_iff F k' _).1 le_rfl j l h (h'.trans hk)

/-- The subobject `relations F k` is contained in the kernel of `toObj F k`. Auxiliary to
Proposition 1.8.1 of Tôhoku §1.8. -/
theorem relations_le_kernelSubobject_toObj (k : J) :
    relations F k ≤ kernelSubobject (toObj F k) := by
  rw [relations_le_iff]
  intro j l h h'
  exact kernelSubobject_factors _ _ (relation_toObj F h h')

variable {F} in
/-- The kernel of the morphism from the direct sum `∐ F.obj` to the inductive limit of `F` is
the supremum of the subobjects `relations F k`: the inductive limit is the quotient of the
direct sum by the relations (Tôhoku §1.8, proof of Proposition 1.8.1, p. 13). -/
theorem isLUB_relations {c : Cocone F} (hc : IsColimit c) :
    IsLUB (Set.range (relations F)) (kernelSubobject (Sigma.desc c.ι.app)) := by
  constructor
  · rintro _ ⟨k, rfl⟩
    rw [relations_le_iff]
    intro j l h _
    refine kernelSubobject_factors _ _ ?_
    simp [relation]
  · intro s hs
    have hr : ∀ (j l : J) (h : j ≤ l), relation F j l h ≫ cokernel.π s.arrow = 0 :=
      fun j l h => (factors_iff_comp_cokernel_π_eq_zero _ _).1
        ((relations_le_iff F l s).1 (hs ⟨l, rfl⟩) j l h le_rfl)
    let c' : Cocone F :=
      { pt := cokernel s.arrow
        ι :=
          { app := fun j => Sigma.ι F.obj j ≫ cokernel.π s.arrow
            naturality := fun j l f => by
              have := hr j l (leOfHom f)
              rw [relation, Preadditive.sub_comp, sub_eq_zero, Category.assoc] at this
              simp only [Functor.const_obj_obj, Functor.const_obj_map, Category.comp_id]
              exact this.symm } }
    have hd : Sigma.desc c.ι.app ≫ hc.desc c' = cokernel.π s.arrow := by
      ext j
      simp [c']
    refine Subobject.le_of_factors ((factors_iff_comp_cokernel_π_eq_zero _ _).2 ?_)
    rw [← hd, kernelSubobject_arrow_comp_assoc, zero_comp]

end DirectedSystem

open DirectedSystem

/-- Proposition 1.8.1 of Tôhoku §1.8, p. 13, kernels: if `C` satisfies AB 5) and `F` is an
inductive system over a directed preorder, the kernel of the canonical morphism from `F.obj i`
to the inductive limit of `F` is the supremum of the kernels of the transition morphisms
`F.obj i ⟶ F.obj k` for `k ≥ i`. The inductive limit is any colimit cocone `c` of `F`. -/
theorem AB5.isLUB_kernelSubobject_ι (h : AB5.{w} C) {J : Type w} [Preorder J]
    [IsDirectedOrder J] (F : J ⥤ C) {c : Cocone F} (hc : IsColimit c) (i : J) :
    IsLUB (Set.range fun k : { k : J // i ≤ k } => kernelSubobject (F.map (homOfLE k.2)))
      (kernelSubobject (c.ι.app i)) := by
  have : HasCoproducts.{w} C := h.ab3
  constructor
  · rintro _ ⟨k, rfl⟩
    exact kernelSubobject_map_le_ι F c k.2
  · intro T hT
    have := mono_sigma_ι F i
    have h₁ : kernelSubobject (c.ι.app i) =
        (Subobject.pullback (Sigma.ι F.obj i)).obj (kernelSubobject (Sigma.desc c.ι.app)) := by
      rw [Subobject.pullback_kernelSubobject]
      simp
    rw [h₁]
    refine (h.isLUB_pullback (Sigma.ι F.obj i) _ (monotone_relations F).directed_le _
      (isLUB_relations hc)).2 ?_
    rintro _ ⟨k, rfl⟩
    obtain ⟨k', hk, hi⟩ := exists_ge_ge k i
    refine le_trans ?_ (hT ⟨⟨k', hi⟩, rfl⟩)
    refine ((Subobject.pullback _).monotone ((monotone_relations F hk).trans
      (relations_le_kernelSubobject_toObj F k'))).trans ?_
    rw [Subobject.pullback_kernelSubobject]
    simp only [ι_toObj F hi]
    exact le_rfl

/-- Proposition 1.8.1 of Tôhoku §1.8, p. 13, the remark in parentheses: if `C` satisfies AB 5),
`F` is an inductive system over a directed preorder and the transition morphisms
`F.obj i ⟶ F.obj k`, `k ≥ i`, are monomorphisms, then the canonical morphism from `F.obj i` to
the inductive limit of `F` is a monomorphism. -/
theorem AB5.mono_ι_app (h : AB5.{w} C) {J : Type w} [Preorder J] [IsDirectedOrder J]
    (F : J ⥤ C) {c : Cocone F} (hc : IsColimit c) (i : J)
    (hF : ∀ (k : J) (hk : i ≤ k), Mono (F.map (homOfLE hk))) : Mono (c.ι.app i) := by
  have hbot : kernelSubobject (c.ι.app i) ≤ ⊥ := by
    refine (h.isLUB_kernelSubobject_ι F hc i).2 ?_
    rintro _ ⟨k, rfl⟩
    have := hF k.1 k.2
    exact (Subobject.mk_eq_bot_iff_zero.2 (kernel.ι_of_mono _)).le
  exact Preadditive.mono_of_kernel_zero (Subobject.mk_eq_bot_iff_zero.1 (le_bot_iff.1 hbot))

/-- Under AB 5), for a morphism `α : F ⟶ G` of inductive systems over a directed preorder whose
components are monomorphisms, a cocone `cF` of `F` and a colimit cocone `cG` of `G`, the kernel
of the composite of `α.app i` and the canonical morphism of `cG` is contained in the kernel of
the canonical morphism of `cF`. Auxiliary to Proposition 1.8.1 of Tôhoku §1.8. -/
theorem AB5.kernelSubobject_app_comp_ι_le (h : AB5.{w} C) {J : Type w} [Preorder J]
    [IsDirectedOrder J] {F G : J ⥤ C} (α : F ⟶ G) [∀ j, Mono (α.app j)] (cF : Cocone F)
    {cG : Cocone G} (hcG : IsColimit cG) (i : J) :
    kernelSubobject (α.app i ≫ cG.ι.app i) ≤ kernelSubobject (cF.ι.app i) := by
  rw [← Subobject.pullback_kernelSubobject]
  refine (h.isLUB_pullback (α.app i) _ (directed_kernelSubobject_map G i) _
    (h.isLUB_kernelSubobject_ι G hcG i)).2 ?_
  rintro _ ⟨k, rfl⟩
  change (Subobject.pullback (α.app i)).obj (kernelSubobject (G.map (homOfLE k.2))) ≤ _
  rw [Subobject.pullback_kernelSubobject]
  simp only [← α.naturality, kernelSubobject_comp_mono]
  exact kernelSubobject_map_le_ι F cF k.2

/-- Proposition 1.8.1 of Tôhoku §1.8, p. 13, exactness, in terms of cocones: if `C` satisfies
AB 5), `α : F ⟶ G` is a morphism of inductive systems over a directed preorder whose components
are monomorphisms, and `f` is the morphism that `α` induces between inductive limits of `F` and
`G`, then `f` is a monomorphism. -/
theorem AB5.mono_of_isColimit (h : AB5.{w} C) {J : Type w} [Preorder J] [IsDirectedOrder J]
    {F G : J ⥤ C} (α : F ⟶ G) [∀ j, Mono (α.app j)] {cF : Cocone F} (hcF : IsColimit cF)
    {cG : Cocone G} (hcG : IsColimit cG) (f : cF.pt ⟶ cG.pt)
    (hf : ∀ j, cF.ι.app j ≫ f = α.app j ≫ cG.ι.app j) : Mono f := by
  have hK : kernelSubobject f = ⊥ := by
    have h₁ := h.isLUB_inf (fun j => imageSubobject (cF.ι.app j))
      (monotone_imageSubobject_ι F cF).directed_le (kernelSubobject f) ⊤
      (isLUB_imageSubobject_ι hcF)
    rw [top_inf_eq] at h₁
    refine le_bot_iff.1 (h₁.2 ?_)
    rintro _ ⟨i, rfl⟩
    change imageSubobject (cF.ι.app i) ⊓ kernelSubobject f ≤ ⊥
    generalize hQ : imageSubobject (cF.ι.app i) ⊓ kernelSubobject f = Q
    have hQ₁ : (imageSubobject (cF.ι.app i)).Factors Q.arrow :=
      hQ ▸ Subobject.inf_arrow_factors_left _ _
    have hQ₂ : Q.arrow ≫ f = 0 :=
      (kernelSubobject_factors_iff f _).1 (hQ ▸ Subobject.inf_arrow_factors_right _ _)
    obtain ⟨P, p₁, _, p₂, hp⟩ := surjective_up_to_refinements_of_epi
      (factorThruImageSubobject (cF.ι.app i)) ((imageSubobject _).factorThru Q.arrow hQ₁)
    have hp' : p₁ ≫ Q.arrow = p₂ ≫ cF.ι.app i := by
      rw [← imageSubobject_arrow_comp (cF.ι.app i), ← reassoc_of% hp,
        Subobject.factorThru_arrow]
    have h₂ : (kernelSubobject (cF.ι.app i)).Factors p₂ := by
      refine Subobject.factors_of_le _ (h.kernelSubobject_app_comp_ι_le α cF hcG i)
        (kernelSubobject_factors _ _ ?_)
      rw [← hf i, ← reassoc_of% hp', hQ₂, comp_zero]
    have h₃ : p₁ ≫ Q.arrow = 0 := by
      rw [hp', (kernelSubobject_factors_iff _ _).1 h₂]
    have h₄ : Q.arrow = 0 := by
      rwa [← cancel_epi p₁, comp_zero]
    exact ((Subobject.mk_arrow Q).symm.trans (Subobject.mk_eq_bot_iff_zero.2 h₄)).le
  exact Preadditive.mono_of_kernel_zero (Subobject.mk_eq_bot_iff_zero.1 hK)

/-- Proposition 1.8.1 of Tôhoku §1.8, p. 13, exactness: if `C` satisfies AB 5) and `J` is a
directed preorder, the inductive limit functor on the inductive systems over `J` preserves
monomorphisms. The inductive limits exist by `hasColimitsOfSize_of_ab3`. -/
theorem AB5.preservesMonomorphisms_colim (h : AB5.{w} C) (J : Type w) [Preorder J]
    [IsDirectedOrder J] :
    haveI := hasColimitsOfSize_of_ab3 h.ab3
    (colim : (J ⥤ C) ⥤ C).PreservesMonomorphisms := by
  have := hasColimitsOfSize_of_ab3 h.ab3
  exact ⟨fun {F G} α _ => h.mono_of_isColimit α (colimit.isColimit F) (colimit.isColimit G) _
    fun j => ι_colimMap α j⟩

/-- `TOHOKU-C1S8-01` (Tôhoku §1.8, Proposition 1.8.1, p. 13).
Proposition 1.8.1 of Tôhoku §1.8, p. 13, exactness: if `C` satisfies AB 5) and `J` is a
directed preorder, the inductive limit functor on the inductive systems over `J` is exact.
mathlib states exactness of the colimit functor as `HasExactColimitsOfShape J C`: the functor
preserves finite limits. It preserves finite colimits by `preservesFiniteColimits_colim`. -/
theorem AB5.hasExactColimitsOfShape (h : AB5.{w} C) (J : Type w) [Preorder J]
    [IsDirectedOrder J] :
    haveI := hasColimitsOfSize_of_ab3 h.ab3
    HasExactColimitsOfShape J C := by
  have := hasColimitsOfSize_of_ab3 h.ab3
  have := h.preservesMonomorphisms_colim J
  exact hasExactColimitsOfShape_of_preservesMono C J

/-- Proposition 1.8.1 of Tôhoku §1.8, p. 13, exactness, in terms of exact sequences: if `C`
satisfies AB 5) and `J` is a directed preorder, the inductive limit functor sends a short exact
sequence `0 ⟶ F′ ⟶ F ⟶ F″ ⟶ 0` of inductive systems over `J` to a short exact sequence. -/
theorem AB5.shortExact_map_colim (h : AB5.{w} C) (J : Type w) [Preorder J] [IsDirectedOrder J]
    {S : ShortComplex (J ⥤ C)} (hS : S.ShortExact) :
    haveI := hasColimitsOfSize_of_ab3 h.ab3
    (S.map (colim : (J ⥤ C) ⥤ C)).ShortExact := by
  have := hasColimitsOfSize_of_ab3 h.ab3
  have := h.hasExactColimitsOfShape J
  exact hS.map_of_exact colim

end ProjectEpisteme.Tohoku
