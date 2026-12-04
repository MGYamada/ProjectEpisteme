/-
Copyright (c) 2026 Masahiko G. Yamada. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import ProjectEpisteme.Abelian.AB5.Subobject

/-!
# The lattice of subobjects, images and inverse images as the Tôhoku paper states them

Library layer of the Abelian track, phase 3A of the design
(`docs/Project_Episteme_Design.md`, §3).

Source: A. Grothendieck, "Sur quelques points d'algèbre homologique", Tôhoku Math. J. 9 (1957),
§1.4, read in M. Barr's English translation, p. 7. Ledger: `docs/ledger/tohoku/TOHOKU.md`.

The paper says that the subobjects of an object `A` of an abelian category form a lattice: the
sup of `P` and `Q` is the image of the direct sum `P ⊕ Q` under the morphism whose components
are the two inclusions, and their inf is the kernel of the morphism from `A` to the product
`(A/P) × (A/Q)` whose components are the two projections, where `A/P` is the cokernel of the
inclusion of `P`. For a morphism `u : A ⟶ B` it defines the image `u(A′)` of a subobject `A′` of
`A` as `Im(ui)`, with `i` the inclusion of `A′`, and the inverse image `u⁻¹(B′)` of a subobject
`B′` of `B` as the kernel of `ju`, with `j : B ⟶ B/B′` the projection.

mathlib's lattice is `CategoryTheory.Subobject A`, in which `P ⊔ Q` is defined as the image of
the morphism from the coproduct and `P ⊓ Q` by a pullback. Its inverse image is the functor
`Subobject.pullback u`, defined by a pullback, and its image is the functor `Subobject.exists u`,
the left adjoint of the inverse image. This file compares them with the descriptions of the
paper.

## Main declarations

* `Tohoku.sup_eq_imageSubobject_coprod_desc`, `Tohoku.sup_eq_imageSubobject_biprod_desc`:
  `P ⊔ Q` is the image of the morphism from the direct sum of `P` and `Q` whose components are
  the inclusions. The direct sum is mathlib's coproduct `P ⨿ Q` in the first statement and the
  biproduct `P ⊞ Q` in the second.
* `Tohoku.inf_eq_kernelSubobject_prod_lift`, `Tohoku.inf_eq_kernelSubobject_biprod_lift`:
  `P ⊓ Q` is the kernel of the morphism from `A` to the product of `A/P` and `A/Q` whose
  components are the projections. The product is `(A/P) ⨯ (A/Q)` in the first statement and the
  biproduct in the second.
* `Tohoku.pullback_obj_eq_kernelSubobject`: `u⁻¹(B′)` is the kernel of `u ≫ j`.
* `Tohoku.exists_obj_eq_imageSubobject`: `u(A′)` is the image of `i ≫ u`.
* `Tohoku.exists_obj_le_iff_le_pullback_obj`: `u(A′) ≤ B′` if and only if `A′ ≤ u⁻¹(B′)`.
* `Tohoku.imageSubobject_eq_kernelSubobject_cokernel_π`: the image of mathlib is the image of the
  paper, the kernel of the cokernel.

## The image

The paper's `Im u` is the kernel of the cokernel of `u` (§1.3, p. 6, ledger row
`TOHOKU-C1S3-D04`). `imageSubobject u` is mathlib's categorical image, the smallest subobject
through which `u` factors. The footnote on p. 6 of the paper says that the two agree in an
abelian category; this is `imageSubobject_eq_kernelSubobject_cokernel_π`, by which every image of
this file can be rewritten as a kernel of a cokernel.

## Direction

mathlib composes in diagrammatic order: the paper's `ui` is `A'.arrow ≫ u` and its `ju` is
`u ≫ cokernel.π B'.arrow`. The inverse image functor `Subobject.pullback u` goes from
`Subobject B` to `Subobject A`, and `Subobject.exists u` from `Subobject A` to `Subobject B`.

## Size, choice and computability

The objects and the morphisms of `C` are in separate universes. Every declaration is a
proposition. The statements use mathlib's chosen kernels, cokernels, images, pullbacks, products,
coproducts and representatives of subobjects, so they depend on `Classical.choice`.
-/

@[expose] public section

namespace ProjectEpisteme.Tohoku

open CategoryTheory Limits

universe v u

variable {C : Type u} [Category.{v} C] [Abelian C]

/-- In an abelian category the categorical image of a morphism `f`, the smallest subobject
through which `f` factors, is the image of the paper, the kernel of the cokernel of `f`
(Tôhoku §1.3, p. 6, with the footnote of that page). -/
theorem imageSubobject_eq_kernelSubobject_cokernel_π {X A : C} (f : X ⟶ A) :
    imageSubobject f = kernelSubobject (cokernel.π f) := by
  refine le_antisymm ?_ ?_
  · exact (imageSubobject_le_iff_factors _ _).2
      (kernelSubobject_factors _ f (cokernel.condition f))
  · have h : f ≫ cokernel.π (imageSubobject f).arrow = 0 :=
      (factors_iff_comp_cokernel_π_eq_zero _ _).1
        ((imageSubobject_le_iff_factors f _).1 le_rfl)
    refine Subobject.le_of_factors ((factors_iff_comp_cokernel_π_eq_zero _ _).2 ?_)
    rw [← cokernel.π_desc f _ h, kernelSubobject_arrow_comp_assoc, zero_comp]

/-! ## The lattice of subobjects -/

/-- `TOHOKU-C1S4-R03` (Tôhoku §1.4, p. 7).
The subobjects of an object `A` of an abelian category form a lattice, mathlib's
`Subobject A`, in which the sup of `P` and `Q` is the image of the direct sum of `P` and `Q`
under the morphism whose components are the inclusions of `P` and `Q` into `A`. Here the direct
sum is the coproduct `P ⨿ Q`; see `sup_eq_imageSubobject_biprod_desc` for the biproduct and
`inf_eq_kernelSubobject_prod_lift` for the inf. The statement is mathlib's
`CategoryTheory.Subobject.sup_eq_imageSubobject`. The image is the categorical image, which is
the kernel of the cokernel by `imageSubobject_eq_kernelSubobject_cokernel_π`. -/
theorem sup_eq_imageSubobject_coprod_desc {A : C} (P Q : Subobject A) :
    P ⊔ Q = imageSubobject (coprod.desc P.arrow Q.arrow) :=
  Subobject.sup_eq_imageSubobject P Q

/-- The sup of two subobjects `P` and `Q` of `A` is the image of the morphism `P ⊞ Q ⟶ A` from
the biproduct whose components are the inclusions of `P` and `Q` (Tôhoku §1.4, p. 7). It is the
statement for the coproduct, carried along the isomorphism `P ⊞ Q ≅ P ⨿ Q`. -/
theorem sup_eq_imageSubobject_biprod_desc {A : C} (P Q : Subobject A) :
    P ⊔ Q = imageSubobject (biprod.desc P.arrow Q.arrow) := by
  rw [sup_eq_imageSubobject_coprod_desc]
  exact le_antisymm
    (imageSubobject_le_of_comp_eq (biprod.isoCoprod _ _).inv _ _ (by ext <;> simp))
    (imageSubobject_le_of_comp_eq (biprod.isoCoprod _ _).hom _ _ (by ext <;> simp))

/-- The inf of two subobjects `P` and `Q` of `A` is the kernel of the morphism from `A` to the
product `(A/P) ⨯ (A/Q)` whose components are the projections onto `A/P` and `A/Q`, the cokernels
of the inclusions of `P` and `Q` (Tôhoku §1.4, p. 7). mathlib defines the inf by a pullback. -/
theorem inf_eq_kernelSubobject_prod_lift {A : C} (P Q : Subobject A) :
    P ⊓ Q = kernelSubobject (prod.lift (cokernel.π P.arrow) (cokernel.π Q.arrow)) := by
  refine le_antisymm (le_kernelSubobject _ _ ?_) (le_inf ?_ ?_)
  · ext
    · simpa using (factors_iff_comp_cokernel_π_eq_zero P _).1
        (Subobject.inf_arrow_factors_left P Q)
    · simpa using (factors_iff_comp_cokernel_π_eq_zero Q _).1
        (Subobject.inf_arrow_factors_right P Q)
  · refine Subobject.le_of_factors ((factors_iff_comp_cokernel_π_eq_zero P _).2 ?_)
    have h :=
      kernelSubobject_arrow_comp (prod.lift (cokernel.π P.arrow) (cokernel.π Q.arrow)) =≫ prod.fst
    rwa [Category.assoc, prod.lift_fst, zero_comp] at h
  · refine Subobject.le_of_factors ((factors_iff_comp_cokernel_π_eq_zero Q _).2 ?_)
    have h :=
      kernelSubobject_arrow_comp (prod.lift (cokernel.π P.arrow) (cokernel.π Q.arrow)) =≫ prod.snd
    rwa [Category.assoc, prod.lift_snd, zero_comp] at h

/-- The inf of two subobjects `P` and `Q` of `A` is the kernel of the morphism from `A` to the
biproduct `(A/P) ⊞ (A/Q)` whose components are the projections onto `A/P` and `A/Q`
(Tôhoku §1.4, p. 7). It is the statement for the product, carried along the isomorphism
`(A/P) ⊞ (A/Q) ≅ (A/P) ⨯ (A/Q)`. -/
theorem inf_eq_kernelSubobject_biprod_lift {A : C} (P Q : Subobject A) :
    P ⊓ Q = kernelSubobject (biprod.lift (cokernel.π P.arrow) (cokernel.π Q.arrow)) := by
  rw [inf_eq_kernelSubobject_prod_lift]
  exact le_antisymm
    (kernelSubobject_le_of_comp_eq _ (biprod.isoProd _ _).inv _ (by ext <;> simp))
    (kernelSubobject_le_of_comp_eq _ (biprod.isoProd _ _).hom _ (by ext <;> simp))

/-! ## Images and inverse images of subobjects -/

/-- `TOHOKU-C1S4-D02` (Tôhoku §1.4, p. 7).
For a morphism `u : A ⟶ B` of an abelian category and a subobject `B'` of `B`, the inverse
image `u⁻¹(B')`, mathlib's `(Subobject.pullback u).obj B'`, is the kernel of the composite of
`u` and the projection `j : B ⟶ B/B'`, the cokernel of the inclusion of `B'`. The paper's `ju`
is `u ≫ cokernel.π B'.arrow`. See `exists_obj_eq_imageSubobject` for the image `u(A')` of a
subobject `A'` of `A`. The inverse image of a quotient of `B` and the direct image of a quotient
of `A`, which the paper defines dually, are not stated. -/
theorem pullback_obj_eq_kernelSubobject {A B : C} (u : A ⟶ B) (B' : Subobject B) :
    (Subobject.pullback u).obj B' = kernelSubobject (u ≫ cokernel.π B'.arrow) := by
  rw [← Subobject.pullback_kernelSubobject, kernelSubobject_cokernel_π_arrow]

/-- For a morphism `u : A ⟶ B` and a subobject `A'` of `A`, the image `u(A')`, mathlib's
`(Subobject.exists u).obj A'`, is the image of the composite of the inclusion `i` of `A'` and
`u` (Tôhoku §1.4, p. 7). The paper's `ui` is `A'.arrow ≫ u`. The statement is mathlib's
`CategoryTheory.Subobject.exists_eq_imageSubobject`. The image is the categorical image, which
is the kernel of the cokernel by `imageSubobject_eq_kernelSubobject_cokernel_π`. -/
theorem exists_obj_eq_imageSubobject {A B : C} (u : A ⟶ B) (A' : Subobject A) :
    (Subobject.exists u).obj A' = imageSubobject (A'.arrow ≫ u) :=
  Subobject.exists_eq_imageSubobject u A'

/-- For a morphism `u : A ⟶ B`, a subobject `A'` of `A` and a subobject `B'` of `B`, the image
`u(A')` is contained in `B'` if and only if `A'` is contained in the inverse image `u⁻¹(B')`.
This is one of the formal properties of the two notions (Tôhoku §1.4, p. 7), mathlib's
adjunction `CategoryTheory.Subobject.existsPullbackAdj`. -/
theorem exists_obj_le_iff_le_pullback_obj {A B : C} (u : A ⟶ B) (A' : Subobject A)
    (B' : Subobject B) :
    (Subobject.exists u).obj A' ≤ B' ↔ A' ≤ (Subobject.pullback u).obj B' :=
  (Subobject.existsPullbackAdj u).gc A' B'

/-! ## Axiom audit -/

/-- info: 'ProjectEpisteme.Tohoku.sup_eq_imageSubobject_coprod_desc' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms sup_eq_imageSubobject_coprod_desc

/-- info: 'ProjectEpisteme.Tohoku.inf_eq_kernelSubobject_prod_lift' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms inf_eq_kernelSubobject_prod_lift

/-- info: 'ProjectEpisteme.Tohoku.pullback_obj_eq_kernelSubobject' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms pullback_obj_eq_kernelSubobject

/-- info: 'ProjectEpisteme.Tohoku.exists_obj_eq_imageSubobject' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms exists_obj_eq_imageSubobject

end ProjectEpisteme.Tohoku
