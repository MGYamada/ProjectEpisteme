/-
Copyright (c) 2026 Masahiko G. Yamada. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.CategoryTheory.Abelian.Subobject

/-!
# Subobjects in an abelian category: images, kernels and inverse images

Library layer of the Abelian track. The lemmas of this file are not items of a source. They
are the facts about the ordered set of subobjects of an object of an abelian category that the
files of `ProjectEpisteme/Abelian/AB5/` use to state and to prove the results of §§1.5–1.10 of
A. Grothendieck, "Sur quelques points d'algèbre homologique", Tôhoku Math. J. 9 (1957), read in
M. Barr's English translation, pp. 8–17.

The paper writes `Im u` and `Ker u` for the image and the kernel of a morphism `u`, as
subobjects (§1.3, p. 6), and `u⁻¹(B)` for the inverse image of a subobject (§1.10, p. 16).
Here they are mathlib's `imageSubobject u`, `kernelSubobject u` and
`(Subobject.pullback u).obj B`. A morphism `g` "comes from" a morphism into the subobject `s`
(§1.9, p. 14) when `s.Factors g`.

## Main declarations

* `imageSubobject_le_iff_factors`: `Im f ≤ s` if and only if `f` factors through `s`.
* `factors_iff_comp_cokernel_π_eq_zero`: `g` factors through `s` if and only if the composite of
  `g` and the cokernel of `s` is zero.
* `isLUB_imageSubobject_sigmaDesc`: the image of a morphism from a direct sum is the supremum
  of the images of its components.
* `isLUB_imageSubobject_ι_comp`: the image of a morphism from a colimit is the supremum of the
  images of its composites with the morphisms of the colimit cocone.
* `map_pullback_eq_inf_mk`: for a monomorphism `m : X ⟶ Y`, the image under `m` of `m⁻¹(s)` is
  `s ⊓ X`.
* `isLUB_pullback_of_epi`: the inverse image under an epimorphism commutes with the supremum of
  a nonempty family of subobjects.

## Size, choice and computability

The objects and the morphisms of `C` are in separate universes. Every declaration is a
proposition. The statements use mathlib's chosen kernels, cokernels, images, pullbacks,
coproducts and representatives of subobjects, so they depend on `Classical.choice`.
-/

@[expose] public section

namespace ProjectEpisteme.Tohoku

open CategoryTheory Limits

universe w v u

variable {C : Type u} [Category.{v} C] [Abelian C]

/-- The image of `f : X ⟶ A` is contained in the subobject `s` of `A` if and only if `f` factors
through `s`. Auxiliary to §§1.5–1.10 of Tôhoku. -/
theorem imageSubobject_le_iff_factors {X A : C} (f : X ⟶ A) (s : Subobject A) :
    imageSubobject f ≤ s ↔ s.Factors f := by
  constructor
  · intro h
    rw [← imageSubobject_arrow_comp f]
    exact Subobject.factors_of_factors_right _
      (Subobject.factors_of_le _ h (Subobject.factors_self _))
  · intro h
    exact imageSubobject_le f (s.factorThru f h) (s.factorThru_arrow f h)

/-- A morphism `g` into `A` factors through the subobject `s` of `A` if and only if its
composite with the cokernel of `s` is zero: in an abelian category a subobject is the kernel of
its cokernel (Tôhoku §1.4, p. 7). -/
theorem factors_iff_comp_cokernel_π_eq_zero {X A : C} (s : Subobject A) (g : X ⟶ A) :
    s.Factors g ↔ g ≫ cokernel.π s.arrow = 0 := by
  constructor
  · intro h
    rw [← s.factorThru_arrow g h, Category.assoc, cokernel.condition, comp_zero]
  · intro h
    exact (Subobject.factors_iff _ _).2
      ⟨Abelian.monoLift s.arrow g h, Abelian.monoLift_comp s.arrow g h⟩

/-- A subobject of `A` is the kernel of its cokernel (Tôhoku §1.4, p. 7). -/
theorem kernelSubobject_cokernel_π_arrow {A : C} (s : Subobject A) :
    kernelSubobject (cokernel.π s.arrow) = s :=
  le_antisymm
    (Subobject.le_of_factors
      ((factors_iff_comp_cokernel_π_eq_zero _ _).2 (kernelSubobject_arrow_comp _)))
    (le_kernelSubobject _ _ (cokernel.condition _))

/-- For an epimorphism `π`, the composite `π ≫ g` factors through the subobject `s` if and only
if `g` does. Auxiliary to §§1.5–1.10 of Tôhoku. -/
theorem factors_epi_comp_iff {X' X A : C} (s : Subobject A) (π : X' ⟶ X) [Epi π] (g : X ⟶ A) :
    s.Factors (π ≫ g) ↔ s.Factors g := by
  rw [factors_iff_comp_cokernel_π_eq_zero, factors_iff_comp_cokernel_π_eq_zero, Category.assoc,
    ← cancel_epi π (g := g ≫ cokernel.π s.arrow), comp_zero]

/-- If `f ≫ g = fg`, the kernel of `f` is contained in the kernel of `fg`. Auxiliary to
Proposition 1.8.1 of Tôhoku §1.8. -/
theorem kernelSubobject_le_of_comp_eq {X Y Z : C} (f : X ⟶ Y) (g : Y ⟶ Z) (fg : X ⟶ Z)
    (h : f ≫ g = fg) : kernelSubobject f ≤ kernelSubobject fg := by
  subst h
  exact kernelSubobject_comp_le f g

/-- If `f ≫ g = fg`, the image of `fg` is contained in the image of `g`. Auxiliary to
Proposition 1.8.1 of Tôhoku §1.8. -/
theorem imageSubobject_le_of_comp_eq {X Y Z : C} (f : X ⟶ Y) (g : Y ⟶ Z) (fg : X ⟶ Z)
    (h : f ≫ g = fg) : imageSubobject fg ≤ imageSubobject g := by
  subst h
  exact imageSubobject_comp_le f g

/-- The image of the morphism `∐ X ⟶ A` with components `f i : X i ⟶ A` is the least upper
bound of the images of the `f i`. This is the remark after AB 3) in Tôhoku §1.5, p. 8, for a
family of morphisms. -/
theorem isLUB_imageSubobject_sigmaDesc {A : C} {ι : Type w} {X : ι → C} [HasCoproduct X]
    (f : ∀ i, X i ⟶ A) :
    IsLUB (Set.range fun i => imageSubobject (f i)) (imageSubobject (Sigma.desc f)) := by
  constructor
  · rintro _ ⟨i, rfl⟩
    exact imageSubobject_le_of_comp_eq (Sigma.ι X i) _ _ (Sigma.ι_comp_desc f i)
  · intro s hs
    have hs' : ∀ i, s.Factors (f i) := fun i =>
      (imageSubobject_le_iff_factors (f i) s).1 (hs ⟨i, rfl⟩)
    refine imageSubobject_le _ (Sigma.desc fun i => s.factorThru (f i) (hs' i)) ?_
    ext i
    simp

/-- The image of a morphism `g` from the point of a colimit cocone is the least upper bound of
the images of the composites of the morphisms of the cocone with `g`. Auxiliary to
Proposition 1.8.1 of Tôhoku §1.8. -/
theorem isLUB_imageSubobject_ι_comp {J : Type*} [Category* J] {F : J ⥤ C} {c : Cocone F}
    (hc : IsColimit c) {A : C} (g : c.pt ⟶ A) :
    IsLUB (Set.range fun j => imageSubobject (c.ι.app j ≫ g)) (imageSubobject g) := by
  constructor
  · rintro _ ⟨j, rfl⟩
    exact imageSubobject_comp_le _ _
  · intro T hT
    have hq : g ≫ cokernel.π T.arrow = 0 := hc.hom_ext fun j => by
      rw [comp_zero, ← Category.assoc]
      exact (factors_iff_comp_cokernel_π_eq_zero _ _).1
        ((imageSubobject_le_iff_factors _ _).1 (hT ⟨j, rfl⟩))
    exact (imageSubobject_le_iff_factors _ _).2 ((factors_iff_comp_cokernel_π_eq_zero _ _).2 hq)

/-- The point of a colimit cocone is the least upper bound of the images of the morphisms of the
cocone. Auxiliary to Proposition 1.8.1 of Tôhoku §1.8. -/
theorem isLUB_imageSubobject_ι {J : Type*} [Category* J] {F : J ⥤ C} {c : Cocone F}
    (hc : IsColimit c) : IsLUB (Set.range fun j => imageSubobject (c.ι.app j)) ⊤ := by
  refine ⟨fun _ _ => le_top, fun s hs => ?_⟩
  have hq : cokernel.π s.arrow = 0 := hc.hom_ext fun j => by
    rw [comp_zero]
    exact (factors_iff_comp_cokernel_π_eq_zero _ _).1
      ((imageSubobject_le_iff_factors _ _).1 (hs ⟨j, rfl⟩))
  exact Subobject.le_of_factors
    ((factors_iff_comp_cokernel_π_eq_zero _ _).2 (by rw [hq, comp_zero]))

/-- For a monomorphism `m : X ⟶ Y`, the image under `m` of the inverse image under `m` of a
subobject `s` of `Y` is the intersection of `s` and `X`, as subobjects of `Y`. Auxiliary to
AB 5) of Tôhoku §1.5. -/
theorem map_pullback_eq_inf_mk {X Y : C} (m : X ⟶ Y) [Mono m] (s : Subobject Y) :
    (Subobject.map m).obj ((Subobject.pullback m).obj s) = s ⊓ Subobject.mk m := by
  rw [← Subobject.exists_iso_map, Subobject.exists_pullback_eq_inf_of_mono]

/-- For a monomorphism `m`, the image under `m` of subobjects reflects the order. Auxiliary to
AB 5) of Tôhoku §1.5. -/
theorem map_le_map_iff {X Y : C} (m : X ⟶ Y) [Mono m] (a b : Subobject X) :
    (Subobject.map m).obj a ≤ (Subobject.map m).obj b ↔ a ≤ b := by
  rw [← Subobject.exists_iso_map, Subobject.exists_le_exists_iff_of_mono]

/-- For an epimorphism `e`, the inverse image under `e` of subobjects reflects the order.
Auxiliary to the proof of Theorem 1.10.1 of Tôhoku §1.10. -/
theorem pullback_le_pullback_iff_of_epi {X Y : C} (e : X ⟶ Y) [Epi e] (Q R : Subobject Y) :
    (Subobject.pullback e).obj Q ≤ (Subobject.pullback e).obj R ↔ Q ≤ R := by
  refine ⟨fun h => Subobject.le_of_factors ?_, fun h => (Subobject.pullback e).monotone h⟩
  rw [← factors_epi_comp_iff R (Subobject.pullbackπ e Q), (Subobject.isPullback e Q).w,
    ← pullback_factors_iff]
  exact Subobject.factors_of_le _ h (Subobject.factors_self _)

/-- The inverse image under an epimorphism `e : X ⟶ Y` commutes with the supremum of a nonempty
family of subobjects of `Y`. The family is nonempty: the inverse image of the supremum `0` of
the empty family is the kernel of `e`. Auxiliary to the proof of Theorem 1.10.1 of Tôhoku
§1.10, p. 17. -/
theorem isLUB_pullback_of_epi {X Y : C} (e : X ⟶ Y) [Epi e] {ι : Type*} [Nonempty ι]
    (P : ι → Subobject Y) (s : Subobject Y) (hs : IsLUB (Set.range P) s) :
    IsLUB (Set.range fun i => (Subobject.pullback e).obj (P i))
      ((Subobject.pullback e).obj s) := by
  constructor
  · rintro _ ⟨i, rfl⟩
    exact (Subobject.pullback e).monotone (hs.1 ⟨i, rfl⟩)
  · intro T hT
    have hker : kernel.ι e ≫ cokernel.π T.arrow = 0 := by
      refine (factors_iff_comp_cokernel_π_eq_zero T _).1
        (Subobject.factors_of_le _ (hT ⟨Classical.arbitrary ι, rfl⟩) ?_)
      rw [pullback_factors_iff, kernel.condition]
      exact Subobject.factors_zero
    obtain ⟨R, rfl⟩ : ∃ R : Subobject Y, (Subobject.pullback e).obj R = T := by
      refine ⟨kernelSubobject (Abelian.epiDesc e (cokernel.π T.arrow) hker), ?_⟩
      rw [Subobject.pullback_kernelSubobject]
      simp only [Abelian.comp_epiDesc]
      exact kernelSubobject_cokernel_π_arrow T
    refine (Subobject.pullback e).monotone (hs.2 ?_)
    rintro _ ⟨i, rfl⟩
    exact (pullback_le_pullback_iff_of_epi e _ _).1 (hT ⟨i, rfl⟩)

end ProjectEpisteme.Tohoku
