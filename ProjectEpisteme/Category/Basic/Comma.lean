/-
Copyright (c) 2026 Masahiko G. Yamada. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.CategoryTheory.Comma.Basic
public import Mathlib.CategoryTheory.EqToHom

/-!
# The functor into a comma category induced by a natural transformation

Library layer of the Category track. For functors `F : C₀ ⥤ D`, `G : C₁ ⥤ D`, `Q₀ : X ⥤ C₀`,
`Q₁ : X ⥤ C₁` and a natural transformation `θ : Q₀ ⋙ F ⟶ Q₁ ⋙ G`, `Comma.liftFunctor` is the
functor `X ⥤ Comma F G` sending `x` to `⟨Q₀ x, Q₁ x, θ x⟩`. It is the functor in the strict
universal property of comma categories. mathlib has the special cases
`Functor.toStructuredArrow` and `Functor.toCostructuredArrow`; this general form is a candidate
for upstreaming.
-/

@[expose] public section

namespace CategoryTheory

universe v₀ v₁ v₂ v₃ u₀ u₁ u₂ u₃

variable {C₀ : Type u₀} [Category.{v₀} C₀] {C₁ : Type u₁} [Category.{v₁} C₁]
  {D : Type u₂} [Category.{v₂} D] {X : Type u₃} [Category.{v₃} X]

namespace Comma

/-- The functor `X ⥤ Comma F G` determined by `Q₀`, `Q₁` and `θ : Q₀ ⋙ F ⟶ Q₁ ⋙ G`. -/
@[simps]
def liftFunctor (F : C₀ ⥤ D) (G : C₁ ⥤ D) (Q₀ : X ⥤ C₀) (Q₁ : X ⥤ C₁)
    (θ : Q₀ ⋙ F ⟶ Q₁ ⋙ G) : X ⥤ Comma F G where
  obj x := ⟨Q₀.obj x, Q₁.obj x, θ.app x⟩
  map f := ⟨Q₀.map f, Q₁.map f, θ.naturality f⟩

/-- Whiskering the canonical transformation of `Comma F G` by `liftFunctor` gives back `θ`,
up to the equalities `liftFunctor ⋙ fst = Q₀` and `liftFunctor ⋙ snd = Q₁`. Both hold by
definition, so any proofs of them may be supplied. -/
theorem whiskerLeft_liftFunctor_natTrans (F : C₀ ⥤ D) (G : C₁ ⥤ D) (Q₀ : X ⥤ C₀)
    (Q₁ : X ⥤ C₁) (θ : Q₀ ⋙ F ⟶ Q₁ ⋙ G) (h₀ : liftFunctor F G Q₀ Q₁ θ ⋙ fst F G = Q₀)
    (h₁ : liftFunctor F G Q₀ Q₁ θ ⋙ snd F G = Q₁) :
    Functor.whiskerLeft (liftFunctor F G Q₀ Q₁ θ) (natTrans F G) ≫ eqToHom (congrArg (· ⋙ G) h₁) =
      eqToHom (congrArg (· ⋙ F) h₀) ≫ θ := by
  ext x
  simp only [NatTrans.comp_app, eqToHom_app]
  exact (Category.comp_id _).trans (Category.id_comp _).symm

/-- The strict universal property of comma categories: functors `H : X ⥤ Comma F G` with
`H ⋙ fst = Q₀` and `H ⋙ snd = Q₁` correspond to natural transformations `Q₀ ⋙ F ⟶ Q₁ ⋙ G`. -/
def liftEquiv (F : C₀ ⥤ D) (G : C₁ ⥤ D) (Q₀ : X ⥤ C₀) (Q₁ : X ⥤ C₁) :
    {H : X ⥤ Comma F G // H ⋙ fst F G = Q₀ ∧ H ⋙ snd F G = Q₁} ≃ (Q₀ ⋙ F ⟶ Q₁ ⋙ G) where
  toFun H := eqToHom (congrArg (· ⋙ F) H.2.1.symm) ≫
    Functor.whiskerLeft H.1 (natTrans F G) ≫ eqToHom (congrArg (· ⋙ G) H.2.2)
  invFun θ := ⟨liftFunctor F G Q₀ Q₁ θ, rfl, rfl⟩
  left_inv := by
    rintro ⟨H, h₀, h₁⟩
    subst h₀ h₁
    have e : eqToHom (congrArg (· ⋙ F) (rfl : H ⋙ fst F G = H ⋙ fst F G).symm) ≫
        Functor.whiskerLeft H (natTrans F G) ≫
          eqToHom (congrArg (· ⋙ G) (rfl : H ⋙ snd F G = H ⋙ snd F G)) =
        Functor.whiskerLeft H (natTrans F G) := by
      ext x
      simp only [NatTrans.comp_app, eqToHom_app]
      exact (Category.id_comp _).trans (Category.comp_id _)
    exact Subtype.ext (congrArg (liftFunctor F G _ _) e)
  right_inv θ := by
    ext x
    simp only [NatTrans.comp_app, eqToHom_app, Functor.whiskerLeft_app]
    exact (Category.id_comp _).trans (Category.comp_id _)

@[simp]
lemma liftEquiv_symm_apply_coe (F : C₀ ⥤ D) (G : C₁ ⥤ D) (Q₀ : X ⥤ C₀) (Q₁ : X ⥤ C₁)
    (θ : Q₀ ⋙ F ⟶ Q₁ ⋙ G) : ((liftEquiv F G Q₀ Q₁).symm θ).1 = liftFunctor F G Q₀ Q₁ θ :=
  rfl

lemma liftEquiv_apply_app (F : C₀ ⥤ D) (G : C₁ ⥤ D) (Q₀ : X ⥤ C₀) (Q₁ : X ⥤ C₁)
    (H : {H : X ⥤ Comma F G // H ⋙ fst F G = Q₀ ∧ H ⋙ snd F G = Q₁}) (x : X) :
    (liftEquiv F G Q₀ Q₁ H).app x =
      eqToHom (congrArg F.obj (Functor.congr_obj H.2.1 x).symm) ≫ (H.1.obj x).hom ≫
        eqToHom (congrArg G.obj (Functor.congr_obj H.2.2 x)) := by
  simp only [liftEquiv, Equiv.coe_fn_mk, NatTrans.comp_app, eqToHom_app, Functor.whiskerLeft_app]
  rfl

end Comma

end CategoryTheory
