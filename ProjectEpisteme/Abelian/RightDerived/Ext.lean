/-
Copyright (c) 2026 Masahiko G. Yamada. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Algebra.Category.Grp.Zero
public import Mathlib.Algebra.Homology.DerivedCategory.Ext.EnoughInjectives
public import Mathlib.CategoryTheory.Preadditive.Yoneda.Limits
public import ProjectEpisteme.Abelian.RightDerived.Universal

/-!
# The right derived functors of `Hom(X, −)` and mathlib's `Ext`

Library layer of the Abelian track, phase 3D of the design
(`docs/Project_Episteme_Design.md`, §3).

Source: A. Grothendieck, "Sur quelques points d'algèbre homologique", Tôhoku Math. J. 9 (1957),
§2.3, read in M. Barr's English translation, pp. 25–26, with Proposition 2.2.1 of §2.2, p. 22.
Ledger: `docs/ledger/tohoku/TOHOKU.md`, row `TOHOKU-C2S3-R05`.

For an abelian category `C` in which every object is a subobject of an injective object, the
paper writes `Extᵖ(A, B)` for the right derived functors of `Hom(A, B)` with respect to `B`,
and says that they form a cohomological functor in `B` and that `Ext⁰(A, B) = Hom(A, B)`,
because `Hom` is left exact. mathlib's `CategoryTheory.Abelian.Ext X Y n` is not defined in this
way: it is a small type in bijection with the morphisms from `X` to the shift of `Y` by `n`,
both as complexes concentrated in degree 0, in the localization of the cochain complexes with
respect to the quasi-isomorphisms, that is, in the derived category. This file compares the two
as ∂-functors in the second variable, for a fixed first variable `X`: the functors, and the
connecting morphisms of the short exact sequences.

The comparison does not use an injective resolution. The functors `Ext X − n` with the
composition with the class of a short exact sequence form an exact ∂-functor, by mathlib's
covariant long exact sequence of `Ext`. They vanish on the injective objects in the positive
degrees, so they are effaceable there and the ∂-functor is universal, by Proposition 2.2.1
(`DeltaFunctor.isUniversal_of_effaceable`). The ∂-functor of the right derived functors of
`Hom(X, −)` is universal too, and both are `Hom(X, −)` in degree 0, so they are isomorphic by a
unique isomorphism of ∂-functors over the identification in degree 0.

## Setting

`C` is an abelian category with objects in `Type u` and morphisms in `Type v`, and `X : C`.
`Hom(X, −)` is mathlib's `preadditiveCoyoneda.obj (op X) : C ⥤ AddCommGrpCat.{v}`, its right
derived functors are mathlib's `CategoryTheory.Functor.rightDerived`, and their connecting
morphisms are `rightDerivedδ` of `ProjectEpisteme/Abelian/RightDerived/LongExactSequence.lean`.

`Ext` needs the hypothesis `HasExt.{w} C`, a proposition: the morphisms of the derived category
between the objects of `C` in every degree are `w`-small. Then `Ext X Y n : Type w`. The
declarations on `extDeltaFunctor` hold for every `w`. The comparison with `Hom(X, −)` needs
`w = v`, so that `Ext X Y n` and `X ⟶ Y` are in the same universe. mathlib's
`CategoryTheory.hasExt_of_enoughInjectives` proves `HasExt.{v} C` when `C` has enough
injectives. mathlib does not make it an instance, because a category can have `HasExt.{w} C`
for several `w`. So `HasExt.{v} C` is a hypothesis of the comparison, next to
`EnoughInjectives C`; a caller with enough injectives supplies it with
`have := hasExt_of_enoughInjectives.{v} C`.

## Main declarations

* `extDeltaFunctor X`: the ∂-functor with `extFunctorObj X n`, the functor `Ext X − n`, in
  degree `n`, and with the composition with `hS.extClass` as the connecting morphism of a short
  exact sequence `hS : S.ShortExact`.
* `extDeltaFunctor_isExact`: it is exact.
* `effaceable_extFunctorObj_succ`: with enough injectives, `Ext X − (n + 1)` is effaceable.
* `extDeltaFunctor_isUniversal`: with enough injectives, it is universal.
* `extFunctorObjZeroIso X`: the natural isomorphism `Ext X − 0 ≅ Hom(X, −)` of mathlib's
  `Ext.addEquiv₀`, which is natural by `ext_addEquiv₀_comp_mk₀`.
* `existsUnique_rightDerivedDeltaFunctor_iso_extDeltaFunctor`: the ∂-functor of the right
  derived functors of `Hom(X, −)` is isomorphic to `extDeltaFunctor X`, by a unique isomorphism
  of ∂-functors over `R⁰Hom(X, −) ≅ Hom(X, −) ≅ Ext X − 0`.
* `DeltaFunctor.appIso E n`: the component of degree `n` of an isomorphism of ∂-functors, as a
  natural isomorphism.
* `rightDerivedCoyonedaIsoExt X n`: the component of degree `n` of the isomorphism of the main
  theorem, a natural isomorphism `RⁿHom(X, −) ≅ Ext X − n`, with
  `rightDerivedδ_comp_rightDerivedCoyonedaIsoExt` (it commutes with the connecting morphisms)
  and `rightDerivedCoyonedaIsoExt_zero_hom` (its value in degree 0).

## Direction and sign

`Ext.comp` composes in the order of `≫`: for `x : Ext X Y a` and `y : Ext Y Z b`,
`x.comp y h : Ext X Z c` with `h : a + b = c`. The functor `extFunctorObj X n` sends
`f : Y ⟶ Z` to `x ↦ x.comp (Ext.mk₀ f)`. The class of a short exact sequence
`0 ⟶ S.X₁ ⟶ S.X₂ ⟶ S.X₃ ⟶ 0` is `hS.extClass : Ext S.X₃ S.X₁ 1`, and the connecting morphism
of `extDeltaFunctor X` sends `x : Ext X S.X₃ n` to `x.comp hS.extClass : Ext X S.X₁ (n + 1)`,
with no sign. In degree 0, `Ext.addEquiv₀ : Ext X Y 0 ≃+ (X ⟶ Y)` is the inverse of `Ext.mk₀`.

The isomorphism of ∂-functors of the main theorem is characterized by its uniqueness. This file
gives no formula for its components of positive degree in terms of an injective resolution of
the second variable, and a sign in such a formula would be part of the isomorphism. The first
variable is fixed: this file has no statement on the functoriality in `X`, on the ∂-functor in
the first variable, or on `Ext¹` and the classes of extensions.

## Size, choice and computability

`extDeltaFunctor X : DeltaFunctor C AddCommGrpCat.{w}` for `HasExt.{w} C`, and the comparison is
between ∂-functors from `C` to `AddCommGrpCat.{v}`. `DeltaFunctor.appIso` is not marked
`noncomputable`; the other definitions are.
`extDeltaFunctor` and `extFunctorObjZeroIso` depend on `Classical.choice` through mathlib's
`Ext`, a shrunk type of morphisms of a localization. `rightDerivedCoyonedaIsoExt` chooses, with
`Classical.choice`, the isomorphism of the main theorem; by its uniqueness the result does not
depend on the choice (`rightDerivedCoyonedaIsoExt_eq_appIso`).
-/

@[expose] public section

namespace ProjectEpisteme

open CategoryTheory Opposite Abelian

universe w v v' u u'

variable {C : Type u} [Category.{v} C] [Abelian C]

namespace DeltaFunctor

variable {D : Type u'} [Category.{v'} D] [Preadditive D] {T T' : DeltaFunctor C D}

/-- The component of degree `n` of an isomorphism of ∂-functors `T ≅ T'` is a natural
isomorphism `Tⁿ ≅ T'ⁿ`, because the morphisms of ∂-functors compose degree by degree.
Tôhoku §2.1, p. 21. -/
def appIso (E : T ≅ T') (n : ℕ) : T.obj n ≅ T'.obj n where
  hom := E.hom.app n
  inv := E.inv.app n
  hom_inv_id := by rw [← comp_app, E.hom_inv_id, id_app]
  inv_hom_id := by rw [← comp_app, E.inv_hom_id, id_app]

/-- The morphism of `appIso E n` is the component of degree `n` of `E.hom`. -/
@[simp]
theorem appIso_hom (E : T ≅ T') (n : ℕ) : (appIso E n).hom = E.hom.app n :=
  rfl

/-- The inverse of `appIso E n` is the component of degree `n` of `E.inv`. -/
@[simp]
theorem appIso_inv (E : T ≅ T') (n : ℕ) : (appIso E n).inv = E.inv.app n :=
  rfl

end DeltaFunctor

section ExtDeltaFunctor

variable [HasExt.{w} C]

/-- The ∂-functor of mathlib's `Ext` in its second variable, in the degrees `n ≥ 0`, for a
fixed first variable `X`. The functor of degree `n` is `extFunctorObj X n`, which sends `Y` to
the group `Ext X Y n` and `f : Y ⟶ Z` to `x ↦ x.comp (Ext.mk₀ f)`; it is additive by an
instance of mathlib. The connecting morphism of a short exact sequence `hS : S.ShortExact`
sends `x : Ext X S.X₃ n` to `x.comp hS.extClass : Ext X S.X₁ (n + 1)`, where
`hS.extClass : Ext S.X₃ S.X₁ 1` is the class of the sequence. Axiom (i) is
`ShortExact.extClass_naturality` and axiom (ii) is `ShortExact.comp_extClass` and
`ShortExact.extClass_comp`, with the associativity of `Ext.comp` (Tôhoku §2.1, p. 20). -/
noncomputable def extDeltaFunctor (X : C) : DeltaFunctor C AddCommGrpCat.{w} where
  obj n := extFunctorObj X n
  δ hS n := AddCommGrpCat.ofHom (hS.extClass.postcomp X rfl)
  δ_naturality hS hS' φ n := by
    ext (x : Ext X _ n)
    exact (Ext.comp_assoc x (Ext.mk₀ φ.τ₃) hS'.extClass (add_zero n) (zero_add 1) rfl).trans
      ((congrArg (fun y => x.comp y rfl) (hS.extClass_naturality hS' φ).symm).trans
        (Ext.comp_assoc x hS.extClass (Ext.mk₀ φ.τ₁) rfl (add_zero 1) rfl).symm)
  map_g_δ hS n := by
    ext (x : Ext X _ n)
    exact (Ext.comp_assoc x (Ext.mk₀ _) hS.extClass (add_zero n) (zero_add 1) rfl).trans
      ((congrArg (fun y => x.comp y rfl) hS.comp_extClass).trans (Ext.comp_zero x _ _ _ _))
  δ_map_f hS n := by
    ext (x : Ext X _ n)
    exact (Ext.comp_assoc x hS.extClass (Ext.mk₀ _) rfl (add_zero 1) rfl).trans
      ((congrArg (fun y => x.comp y rfl) hS.extClass_comp).trans (Ext.comp_zero x _ _ _ _))

/-- The functor of degree `n` of the ∂-functor `extDeltaFunctor X` is `extFunctorObj X n`. -/
@[simp]
theorem extDeltaFunctor_obj (X : C) (n : ℕ) : (extDeltaFunctor X).obj n = extFunctorObj X n :=
  rfl

/-- The connecting morphisms of the ∂-functor `extDeltaFunctor X` are the compositions with the
class `hS.extClass` of the short exact sequence. -/
@[simp]
theorem extDeltaFunctor_δ (X : C) {S : ShortComplex C} (hS : S.ShortExact) (n : ℕ) :
    (extDeltaFunctor X).δ hS n = AddCommGrpCat.ofHom (hS.extClass.postcomp X rfl) :=
  rfl

/-- The ∂-functor `extDeltaFunctor X` is exact: for every short exact sequence
`0 ⟶ A′ ⟶ A ⟶ A″ ⟶ 0` the long sequence
`Ext X A′ 0 ⟶ Ext X A 0 ⟶ Ext X A″ 0 ⟶ Ext X A′ 1 ⟶ ⋯` is exact. This is mathlib's covariant
long exact sequence of `Ext`, which comes from the distinguished triangle of the short exact
sequence in the derived category (Tôhoku §2.1, p. 21). -/
theorem extDeltaFunctor_isExact (X : C) : (extDeltaFunctor X).IsExact where
  map_exact hS n := Ext.covariant_sequence_exact₂' X hS n
  map_g_δ_exact hS n := Ext.covariant_sequence_exact₃' X hS n (n + 1) rfl
  δ_map_f_exact hS n := Ext.covariant_sequence_exact₁' X hS n (n + 1) rfl

/-- If `C` has enough injectives, the functors `Ext X − (n + 1)` of positive degree are
effaceable: `Ext X I (n + 1)` is zero for an injective object `I`, and every object has a
monomorphism into an injective object (Tôhoku §2.2, p. 22). -/
theorem effaceable_extFunctorObj_succ [EnoughInjectives C] (X : C) (n : ℕ) :
    Effaceable (extFunctorObj X (n + 1)) :=
  Effaceable.of_isZero_obj_of_injective fun I _ =>
    @AddCommGrpCat.isZero_of_subsingleton ((extFunctorObj X (n + 1)).obj I)
      (Ext.subsingleton_of_injective X I n)

/-- If `C` has enough injectives, the ∂-functor `extDeltaFunctor X` is universal: it is exact
and effaceable in the positive degrees (Proposition 2.2.1 of Tôhoku §2.2, p. 22). -/
theorem extDeltaFunctor_isUniversal [EnoughInjectives C] (X : C) :
    (extDeltaFunctor X).IsUniversal :=
  DeltaFunctor.isUniversal_of_effaceable _ (extDeltaFunctor_isExact X)
    (effaceable_extFunctorObj_succ X)

end ExtDeltaFunctor

section Comparison

variable [HasExt.{v} C]

/-- The bijection `Ext.addEquiv₀ : Ext X Y 0 ≃+ (X ⟶ Y)` is natural in `Y`: it sends the
composite of `x : Ext X Y 0` with the class `Ext.mk₀ f` of `f : Y ⟶ Z` to the composite of the
morphism of `x` with `f`. -/
theorem ext_addEquiv₀_comp_mk₀ {X Y Z : C} (x : Ext X Y 0) (f : Y ⟶ Z) :
    Ext.addEquiv₀ (x.comp (Ext.mk₀ f) (add_zero 0)) = Ext.addEquiv₀ x ≫ f := by
  apply Ext.addEquiv₀.symm.injective
  rw [AddEquiv.symm_apply_apply, Ext.addEquiv₀_symm_apply, ← Ext.mk₀_comp_mk₀,
    Ext.mk₀_addEquiv₀_apply]

/-- The natural isomorphism `Ext X − 0 ≅ Hom(X, −)` between `extFunctorObj X 0` and
`preadditiveCoyoneda.obj (op X)`: at `Y` it is mathlib's `Ext.addEquiv₀ : Ext X Y 0 ≃+ (X ⟶ Y)`,
whose inverse is `Ext.mk₀`. The hypothesis `HasExt.{v} C` puts `Ext X Y 0` in the universe of
`X ⟶ Y`. This is `Ext⁰(A, B) = Hom(A, B)` for mathlib's `Ext` (Tôhoku §2.3, p. 26). -/
noncomputable def extFunctorObjZeroIso (X : C) :
    extFunctorObj X 0 ≅ preadditiveCoyoneda.obj (op X) :=
  NatIso.ofComponents (fun Y => (Ext.addEquiv₀ (X := X) (Y := Y)).toAddCommGrpIso)
    (fun {Y Z} f => by
      ext (x : Ext X Y 0)
      exact ext_addEquiv₀_comp_mk₀ x f)

/-- The component at `Y` of `extFunctorObjZeroIso X` sends `x : Ext X Y 0` to the morphism
`Ext.addEquiv₀ x : X ⟶ Y`. -/
@[simp]
theorem extFunctorObjZeroIso_hom_app_apply (X Y : C) (x : Ext X Y 0) :
    (extFunctorObjZeroIso X).hom.app Y x = Ext.addEquiv₀ x :=
  rfl

/-- The component at `Y` of the inverse of `extFunctorObjZeroIso X` sends a morphism
`f : X ⟶ Y` to its class `Ext.mk₀ f : Ext X Y 0`. -/
@[simp]
theorem extFunctorObjZeroIso_inv_app_apply (X Y : C) (f : X ⟶ Y) :
    (extFunctorObjZeroIso X).inv.app Y f = Ext.mk₀ f :=
  rfl

variable [EnoughInjectives C]

/-- `TOHOKU-C2S3-R05` (Tôhoku §2.3, pp. 25–26).
For an abelian category in which every object is a subobject of an injective object, the paper
writes `Extᵖ(A, B)` for the right derived functors of `Hom(A, B)` with respect to `B`; they
form a cohomological functor in `B`, and `Ext⁰(A, B) = Hom(A, B)` because `Hom` is left exact.
mathlib defines `Abelian.Ext` with morphisms in the derived category. This theorem identifies
the two ∂-functors in `B`, for a fixed `A = X`: the functors, `RⁿHom(X, −)` and `Ext X − n`,
and the connecting morphisms, `rightDerivedδ` on one side and the composition with
`ShortExact.extClass` on the other. There is a unique isomorphism of ∂-functors `E` from the
∂-functor of the right derived functors of `preadditiveCoyoneda.obj (op X)` to
`extDeltaFunctor X` whose component of degree 0 is the identification of both sides with
`Hom(X, −)`: the composite of `R⁰Hom(X, −) ≅ Hom(X, −)` and of the inverse `f ↦ Ext.mk₀ f` of
`extFunctorObjZeroIso X`. The theorem gives no formula for `E` in terms of an injective
resolution, and a sign in such a formula is part of `E`. The first variable is fixed, and
`Ext¹` is not compared with the classes of extensions. -/
theorem existsUnique_rightDerivedDeltaFunctor_iso_extDeltaFunctor (X : C) :
    ∃! E : rightDerivedDeltaFunctor (preadditiveCoyoneda.obj (op X)) ≅ extDeltaFunctor X,
      E.hom.app 0 = (preadditiveCoyoneda.obj (op X)).rightDerivedZeroIsoSelf.hom ≫
        (extFunctorObjZeroIso X).inv :=
  existsUnique_rightDerivedDeltaFunctor_iso (preadditiveCoyoneda.obj (op X))
    (extDeltaFunctor_isUniversal X) (extFunctorObjZeroIso X).symm

/-- The natural isomorphism `RⁿHom(X, −) ≅ Ext X − n` between the right derived functor of
degree `n` of `preadditiveCoyoneda.obj (op X)` and `extFunctorObj X n`: the component of degree
`n` of the isomorphism of ∂-functors of
`existsUnique_rightDerivedDeltaFunctor_iso_extDeltaFunctor` (Tôhoku §2.3, pp. 25–26). -/
noncomputable def rightDerivedCoyonedaIsoExt (X : C) (n : ℕ) :
    (preadditiveCoyoneda.obj (op X)).rightDerived n ≅ extFunctorObj X n :=
  DeltaFunctor.appIso
    (existsUnique_rightDerivedDeltaFunctor_iso_extDeltaFunctor X).exists.choose n

/-- The isomorphism `rightDerivedCoyonedaIsoExt X n` is the component of degree `n` of every
isomorphism of ∂-functors `E` whose component of degree 0 is the identification of both sides
with `Hom(X, −)`, because there is only one such `E`. -/
theorem rightDerivedCoyonedaIsoExt_eq_appIso (X : C)
    (E : rightDerivedDeltaFunctor (preadditiveCoyoneda.obj (op X)) ≅ extDeltaFunctor X)
    (hE : E.hom.app 0 = (preadditiveCoyoneda.obj (op X)).rightDerivedZeroIsoSelf.hom ≫
      (extFunctorObjZeroIso X).inv) (n : ℕ) :
    rightDerivedCoyonedaIsoExt X n = DeltaFunctor.appIso E n :=
  have h := existsUnique_rightDerivedDeltaFunctor_iso_extDeltaFunctor X
  congrArg (fun E' => DeltaFunctor.appIso E' n) (h.unique h.exists.choose_spec hE)

/-- In degree 0, `rightDerivedCoyonedaIsoExt X 0` is the composite of mathlib's
`R⁰Hom(X, −) ≅ Hom(X, −)`, which exists because `Hom(X, −)` is left exact, and of the inverse
`f ↦ Ext.mk₀ f` of `extFunctorObjZeroIso X` (Tôhoku §2.3, p. 26). -/
theorem rightDerivedCoyonedaIsoExt_zero_hom (X : C) :
    (rightDerivedCoyonedaIsoExt X 0).hom =
      (preadditiveCoyoneda.obj (op X)).rightDerivedZeroIsoSelf.hom ≫
        (extFunctorObjZeroIso X).inv :=
  (existsUnique_rightDerivedDeltaFunctor_iso_extDeltaFunctor X).exists.choose_spec

/-- The isomorphisms `rightDerivedCoyonedaIsoExt X n` commute with the connecting morphisms of
a short exact sequence `0 ⟶ S.X₁ ⟶ S.X₂ ⟶ S.X₃ ⟶ 0`: the connecting morphism `rightDerivedδ`
of the right derived functors of `Hom(X, −)` corresponds to the composition
`x ↦ x.comp hS.extClass` with the class of the sequence, from `Ext X S.X₃ n` to
`Ext X S.X₁ (n + 1)` (Tôhoku §2.3, pp. 25–26). -/
theorem rightDerivedδ_comp_rightDerivedCoyonedaIsoExt (X : C) {S : ShortComplex C}
    (hS : S.ShortExact) (n : ℕ) :
    rightDerivedδ (preadditiveCoyoneda.obj (op X)) hS n ≫
        (rightDerivedCoyonedaIsoExt X (n + 1)).hom.app S.X₁ =
      (rightDerivedCoyonedaIsoExt X n).hom.app S.X₃ ≫
        AddCommGrpCat.ofHom (hS.extClass.postcomp X rfl) :=
  ((existsUnique_rightDerivedDeltaFunctor_iso_extDeltaFunctor X).exists.choose.hom.comm
    hS n).symm

end Comparison

/-! ## Axiom audit -/

/-- info: 'ProjectEpisteme.extDeltaFunctor_isExact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms extDeltaFunctor_isExact

/-- info: 'ProjectEpisteme.extDeltaFunctor_isUniversal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms extDeltaFunctor_isUniversal

/-- info: 'ProjectEpisteme.extFunctorObjZeroIso' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms extFunctorObjZeroIso

/-- info: 'ProjectEpisteme.existsUnique_rightDerivedDeltaFunctor_iso_extDeltaFunctor' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms existsUnique_rightDerivedDeltaFunctor_iso_extDeltaFunctor

/-- info: 'ProjectEpisteme.rightDerivedCoyonedaIsoExt_eq_appIso' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms rightDerivedCoyonedaIsoExt_eq_appIso

/-- info: 'ProjectEpisteme.rightDerivedCoyonedaIsoExt_zero_hom' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms rightDerivedCoyonedaIsoExt_zero_hom

/-- info: 'ProjectEpisteme.rightDerivedδ_comp_rightDerivedCoyonedaIsoExt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms rightDerivedδ_comp_rightDerivedCoyonedaIsoExt

end ProjectEpisteme
