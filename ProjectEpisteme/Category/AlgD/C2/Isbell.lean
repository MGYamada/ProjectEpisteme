/-
Copyright (c) 2026 Masahiko G. Yamada. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.CategoryTheory.Adjunction.Unique
public import Mathlib.CategoryTheory.Limits.FunctorCategory.Basic
public import Mathlib.CategoryTheory.Limits.Opposites
public import Mathlib.CategoryTheory.Limits.Presheaf
public import ProjectEpisteme.Category.Basic.Codensity

/-!
# alg-d, Chapter 2: Isbell双対 (Isbell duality)

Source: alg-d, 「全ての概念はKan拡張である」, Chapter 2, `isbell.pdf`
(<https://alg-d.com/math/kan_extension/isbell.pdf>), printed date 2026-08-08,
SHA-256 `3603a963d89ab12a01fccd1f827283282c1464e8db073676c64c90189e0e72a8`,
retrieved 2026-11-30. Ledger: `docs/ledger/algd/C2-ISBELL.md`.

## Conventions

* `z` and the Yoneda bijection are stated for a locally small `C : Type u` with
  `[Category.{v} C]`. From 定理 1 on, `C` is small: `C : Type v` with `[SmallCategory C]`.
  `Set^C` is `C ⥤ Type v`, and `Ĉ = Set^{C^op}` is `Cᵒᵖ ⥤ Type v`.
* `z : C → (Set^C)^op`, `z(a) = Hom_C(a, −)`, is `coyonedaOp C := coyoneda.rightOp`.
* The Yoneda embedding `y` in the Kan extensions is mathlib's `uliftYoneda.{v}`, which is
  isomorphic to `yoneda` for small `C` (`uliftYonedaIsoYoneda`), as in 「例：位相空間上の層 その2」.
  `Hom_{(Set^C)^op}(z(−), X)` is then mathlib's `Presheaf.restrictedULiftYoneda.{v} (coyonedaOp C)`.
* `G†F` and `G‡F` are mathlib's `G.leftKanExtension F` and `G.rightKanExtension F`; the extended
  functor is the second argument.
* `O := y†z` and `Spec := z†y` are left Kan extensions, as on p.2 of the source, and
  `O ⊣ Spec` is the universal adjunction `y†z ⊣ z†y` of 定理 2. The proof of 定理 3 uses the
  right Kan extensions `y‡z ≅ y†z` and `z‡y ≅ z†y`.
* The codensity monad of `y` is `Functor.codensityMonad`, the monad on `y‡y` from the library
  layer (`ProjectEpisteme/Category/Basic/Codensity.lean`); mathlib has none at the pin. "Coincides
  with" in 定理 3 is an isomorphism of monads.
* The source relies on 「Kan拡張」 (the universal adjunction, 系 28 and 定理 45). Source-layer
  modules do not import each other, so the facts needed here are proved in this module.
-/

@[expose] public section

noncomputable section

namespace ProjectEpisteme.AlgD.Isbell

open CategoryTheory Limits Functor Opposite

universe v u

/-! ## The functor `z` -/

section Z

variable (C : Type u) [Category.{v} C]

/-- `ALGD-C2-ISBELL-D01` (prose, p.1).
`z : C → (Set^C)^op` is the opposite of the Yoneda embedding `C^op → Set^C` of `C^op`:
`z(a) = Hom_C(a, −)`. -/
abbrev coyonedaOp : C ⥤ (C ⥤ Type v)ᵒᵖ := coyoneda.rightOp

/-- `ALGD-C2-ISBELL-R01` (prose, p.1).
By the Yoneda lemma, `Hom_{(Set^C)^op}(P, z(a)) ≅ P a`, by `θ ↦ θ_a(id_a)`. -/
theorem coyonedaOp_hom_bijective (P : (C ⥤ Type v)ᵒᵖ) (a : C) :
    Function.Bijective fun g : P ⟶ (coyonedaOp C).obj a ↦ g.unop.app a (𝟙 a) :=
  ((opEquiv P _).trans coyonedaEquiv).bijective

end Z

variable (C : Type v) [SmallCategory C]

/-! ## 定理 1: `F‡z ⊣ z‡F` -/

section Theorem1

variable {C} {U : Type u} [Category.{v} U] (F : C ⥤ U)

/-- `u ↦ Hom_U(u, F−)`, as a functor `U → (Set^C)^op`. -/
abbrev restrictCoyoneda : U ⥤ (C ⥤ Type v)ᵒᵖ :=
  (coyoneda ⋙ (whiskeringLeft C U (Type v)).obj F).rightOp

/-- The counit `Hom_U(Fc, F−) → Hom_C(c, −)` in `(Set^C)^op`, coming from `g ↦ F g`. -/
@[simps]
def restrictCoyonedaCounit : F ⋙ restrictCoyoneda F ⟶ coyonedaOp C where
  app c := Quiver.Hom.op { app := fun _ ↦ ↾ fun g ↦ F.map g }
  naturality c c' f := Quiver.Hom.unop_inj (by ext d g; simp)

lemma coyonedaEquiv_cone_π {u : U} (s : Cone (StructuredArrow.proj u F ⋙ coyonedaOp C))
    (j : StructuredArrow u F) {d : C} (g : j.right ⟶ d) :
    coyonedaEquiv (s.π.app (StructuredArrow.mk (j.hom ≫ F.map g))).unop =
      (s.π.app j).unop.app d g := by
  rw [← s.w (StructuredArrow.homMk g : j ⟶ StructuredArrow.mk (j.hom ≫ F.map g))]
  change coyonedaEquiv (coyoneda.map g.op ≫ (s.π.app j).unop) = _
  rw [coyonedaEquiv_comp]
  exact congrArg ((s.π.app j).unop.app d) (coyonedaEquiv_coyoneda_map g)

/-- `ALGD-C2-ISBELL-R02` (proof of 定理 1, p.1).
`(Set^C)^op` is complete, so the pointwise right Kan extension `F‡z` exists, and
`F‡z(u) ≅ Hom_U(u, F−)`: the functor `u ↦ Hom_U(u, F−)` with the counit induced by `F` is a
pointwise right Kan extension of `z` along `F`. -/
def restrictCoyonedaIsPointwise :
    (RightExtension.mk (restrictCoyoneda F) (restrictCoyonedaCounit F)).IsPointwiseRightKanExtension :=
  fun u ↦
  { lift := fun s ↦ Quiver.Hom.op
      { app := fun d ↦ ↾ fun f : u ⟶ F.obj d ↦ coyonedaEquiv (s.π.app (StructuredArrow.mk f)).unop
        naturality := fun d d' g ↦ by
          ext f
          change coyonedaEquiv (s.π.app (StructuredArrow.mk (f ≫ F.map g))).unop =
            s.pt.unop.map g (coyonedaEquiv (s.π.app (StructuredArrow.mk f)).unop)
          rw [map_coyonedaEquiv]
          exact coyonedaEquiv_cone_π F s (StructuredArrow.mk f) g }
    fac := fun s j ↦ by
      apply Quiver.Hom.unop_inj
      ext d g
      exact coyonedaEquiv_cone_π F s j g
    uniq := fun s m hm ↦ by
      apply Quiver.Hom.unop_inj
      ext d f
      change m.unop.app d f = coyonedaEquiv (s.π.app (StructuredArrow.mk f)).unop
      rw [← hm (StructuredArrow.mk f)]
      simp [RightExtension.coneAt, coyonedaEquiv_apply] }

instance : (restrictCoyoneda F).IsRightKanExtension (restrictCoyonedaCounit F) :=
  (restrictCoyonedaIsPointwise F).isRightKanExtension

variable {F} {R : (C ⥤ Type v)ᵒᵖ ⥤ U} {α : coyonedaOp C ⋙ R ⟶ F}

/-- The cone `u → Fc` given by `f : Hom_U(u, F−)^op → P`. -/
@[simps]
abbrev coneOfHom {u : U} {P : (C ⥤ Type v)ᵒᵖ} (f : (restrictCoyoneda F).obj u ⟶ P) :
    Cone (StructuredArrow.proj P (coyonedaOp C) ⋙ F) where
  pt := u
  π :=
    { app := fun j ↦ coyonedaEquiv (f ≫ j.hom).unop
      naturality := fun j j' m ↦ by
        change 𝟙 u ≫ coyonedaEquiv (f ≫ j'.hom).unop = coyonedaEquiv (f ≫ j.hom).unop ≫ F.map m.right
        rw [Category.id_comp, ← StructuredArrow.w m]
        change coyonedaEquiv (coyoneda.map m.right.op ≫ (f ≫ j.hom).unop) =
          coyonedaEquiv (f ≫ j.hom).unop ≫ F.map m.right
        rw [coyonedaEquiv_comp, coyonedaEquiv_coyoneda_map]
        exact (map_coyonedaEquiv (f ≫ j.hom).unop m.right).symm }

variable (h : (RightExtension.mk R α).IsPointwiseRightKanExtension)

variable (α) in
/-- The transformation `P ⇒ Hom_U(u, F−)` given by `k : u → z‡F(P)`,
`x ∈ P c ↦ k ≫ R(x̂) ≫ α_c`, where `x̂ : P → z(c)` corresponds to `x`. -/
def homOfLift {u : U} {P : (C ⥤ Type v)ᵒᵖ} (k : u ⟶ R.obj P) : (restrictCoyoneda F).obj u ⟶ P :=
  Quiver.Hom.op
    { app := fun c ↦ ↾ fun x ↦ k ≫ R.map (coyonedaEquiv.symm x).op ≫ α.app c
      naturality := fun c c' g ↦ by
        ext x
        change k ≫ R.map (coyonedaEquiv.symm (P.unop.map g x)).op ≫ α.app c' =
          (k ≫ R.map (coyonedaEquiv.symm x).op ≫ α.app c) ≫ F.map g
        rw [coyonedaEquiv_symm_map, op_comp, R.map_comp, Category.assoc, Category.assoc,
          Category.assoc, ← α.naturality g]
        rfl }

lemma homOfLift_unop_app {u : U} {P : (C ⥤ Type v)ᵒᵖ} (k : u ⟶ R.obj P) (c : C)
    (x : P.unop.obj c) :
    (homOfLift α k).unop.app c x = k ≫ R.map (coyonedaEquiv.symm x).op ≫ α.app c :=
  rfl

/-- `z‡F(P)` is the limit of `F` over `P ↓ z`. -/
abbrev isLim (P : (C ⥤ Type v)ᵒᵖ) : IsLimit ((RightExtension.mk R α).coneAt P) := h P

/-- The bijection `Hom_{(Set^C)^op}(F‡z(u), P) ≅ Hom_U(u, z‡F(P))` of the proof of 定理 1. -/
def isbellHomEquiv (u : U) (P : (C ⥤ Type v)ᵒᵖ) :
    ((restrictCoyoneda F).obj u ⟶ P) ≃ (u ⟶ R.obj P) where
  toFun f := (isLim h P).lift (coneOfHom f)
  invFun k := homOfLift α k
  left_inv f := by
    apply Quiver.Hom.unop_inj
    ext c x
    change (homOfLift α ((isLim h P).lift (coneOfHom f))).unop.app c x = f.unop.app c x
    rw [homOfLift_unop_app]
    refine ((isLim h P).fac (coneOfHom f) (StructuredArrow.mk (coyonedaEquiv.symm x).op)).trans ?_
    change coyonedaEquiv (coyonedaEquiv.symm x ≫ f.unop) = f.unop.app c x
    rw [coyonedaEquiv_comp, Equiv.apply_symm_apply]
  right_inv k := (isLim h P).hom_ext fun j ↦ by
    change (isLim h P).lift (coneOfHom (homOfLift α k)) ≫ _ = _
    rw [(isLim h P).fac]
    change coyonedaEquiv (j.hom.unop ≫ (homOfLift α k).unop) = k ≫ R.map j.hom ≫ α.app j.right
    rw [coyonedaEquiv_comp, homOfLift_unop_app, Equiv.symm_apply_apply]
    rfl

lemma isbellHomEquiv_naturality_left {u' u : U} {P : (C ⥤ Type v)ᵒᵖ} (f : u' ⟶ u)
    (x : (restrictCoyoneda F).obj u ⟶ P) :
    isbellHomEquiv h u' P ((restrictCoyoneda F).map f ≫ x) = f ≫ isbellHomEquiv h u P x :=
  (isLim h P).hom_ext fun j ↦ by
    change (isLim h P).lift (coneOfHom ((restrictCoyoneda F).map f ≫ x)) ≫ _ =
      (f ≫ (isLim h P).lift (coneOfHom x)) ≫ _
    rw [Category.assoc, (isLim h P).fac, (isLim h P).fac]
    change coyonedaEquiv (((restrictCoyoneda F).map f ≫ x) ≫ j.hom).unop =
      f ≫ coyonedaEquiv (x ≫ j.hom).unop
    rw [Category.assoc, unop_comp, coyonedaEquiv_comp]
    rfl

lemma isbellHomEquiv_naturality_right {u : U} {P P' : (C ⥤ Type v)ᵒᵖ}
    (x : (restrictCoyoneda F).obj u ⟶ P) (g : P ⟶ P') :
    isbellHomEquiv h u P' (x ≫ g) = isbellHomEquiv h u P x ≫ R.map g :=
  (isLim h P').hom_ext fun j ↦ by
    have := (isLim h P).fac (coneOfHom x) (StructuredArrow.mk (g ≫ j.hom))
    change (isLim h P').lift (coneOfHom (x ≫ g)) ≫ _ =
      ((isLim h P).lift (coneOfHom x) ≫ R.map g) ≫ R.map j.hom ≫ α.app j.right
    rw [(isLim h P').fac, Category.assoc, ← R.map_comp_assoc]
    refine Eq.trans ?_ this.symm
    change coyonedaEquiv ((x ≫ g) ≫ j.hom).unop = coyonedaEquiv (x ≫ g ≫ j.hom).unop
    rw [Category.assoc]

/-- The adjunction `F‡z ⊣ z‡F` of 定理 1, for `F‡z = Hom_U(−, F−)` and any pointwise right Kan
extension `z‡F`. -/
def isbellAdjunction' : restrictCoyoneda F ⊣ R :=
  Adjunction.mkOfHomEquiv
    { homEquiv := isbellHomEquiv h
      homEquiv_naturality_left_symm := fun {u' u P} f k ↦ by
        rw [Equiv.symm_apply_eq, isbellHomEquiv_naturality_left, Equiv.apply_symm_apply]
      homEquiv_naturality_right := fun x g ↦ isbellHomEquiv_naturality_right h x g }

/-- The unit of `isbellAdjunction'` at `F c`, followed by the image under `z‡F` of the counit of
`F‡z` and by the counit of `z‡F`, is the identity of `F c`. For `F = y` this is the equation
that identifies the monad of the adjunction with the codensity monad of `y`
(`Adjunction.codensityMonadIso`). -/
lemma isbellAdjunction'_unit_app_comp (c : C) :
    (isbellAdjunction' h).unit.app (F.obj c) ≫ R.map ((restrictCoyonedaCounit F).app c) ≫
      α.app c = 𝟙 (F.obj c) := by
  have fac := (isLim h ((coyonedaOp C).obj c)).fac
    (coneOfHom ((restrictCoyonedaCounit F).app c)) (StructuredArrow.mk (𝟙 _))
  have unit : (isbellAdjunction' h).unit.app (F.obj c) ≫
      R.map ((restrictCoyonedaCounit F).app c) =
      (isLim h ((coyonedaOp C).obj c)).lift (coneOfHom ((restrictCoyonedaCounit F).app c)) :=
    ((isbellAdjunction' h).homEquiv_unit (F.obj c) ((coyonedaOp C).obj c)
      ((restrictCoyonedaCounit F).app c)).symm.trans
      (DFunLike.congr_fun (congrFun (congrFun (Adjunction.mkOfHomEquiv_homEquiv _) (F.obj c))
        ((coyonedaOp C).obj c)) ((restrictCoyonedaCounit F).app c))
  rw [← Category.assoc, unit]
  refine Eq.trans ?_ (fac.trans ?_)
  · simp
  · change coyonedaEquiv ((restrictCoyonedaCounit F).app c ≫ 𝟙 _).unop = 𝟙 (F.obj c)
    rw [Category.comp_id, coyonedaEquiv_apply]
    exact F.map_id c

variable (F)

/-- `F‡z ⊣ z‡F` for mathlib's chosen Kan extensions. -/
def rightKanAdjunction [(coyonedaOp C).HasPointwiseRightKanExtension F] :
    F.rightKanExtension (coyonedaOp C) ⊣ (coyonedaOp C).rightKanExtension F :=
  (isbellAdjunction' ((coyonedaOp C).isPointwiseRightKanExtensionOfIsRightKanExtension
    ((coyonedaOp C).rightKanExtension F) ((coyonedaOp C).rightKanExtensionCounit F))).ofNatIsoLeft
    (Functor.rightKanExtensionUnique (F.rightKanExtension (coyonedaOp C))
      (F.rightKanExtensionCounit (coyonedaOp C)) (restrictCoyoneda F)
      (restrictCoyonedaCounit F)).symm

/-- `ALGD-C2-ISBELL-01` (定理 1, p.1–2).
For a small category `C`, a category `U` and `F : C → U` such that the pointwise right Kan
extension `z‡F` exists, `F‡z ⊣ z‡F : (Set^C)^op → U`. -/
theorem rightKanExtension_adjunction [(coyonedaOp C).HasPointwiseRightKanExtension F] :
    Nonempty (F.rightKanExtension (coyonedaOp C) ⊣ (coyonedaOp C).rightKanExtension F) :=
  ⟨rightKanAdjunction F⟩

end Theorem1

/-! ## 定理 2: `y†z ≅ y‡z`, `z†y ≅ z‡y`, and Isbell duality -/

section Duality

/-- The unit `y(c) → Hom(z−, z c)`, `f ↦ z f`. -/
@[simps]
def restrictedUnit :
    uliftYoneda.{v} ⟶ coyonedaOp C ⋙ Presheaf.restrictedULiftYoneda.{v} (coyonedaOp C) where
  app c := uliftYonedaMap.{v} (coyonedaOp C) c
  naturality c c' f := by
    ext d g
    exact congrArg ULift.up ((coyonedaOp C).map_comp g.down f)

lemma uliftYonedaEquiv_cocone_ι {X : (C ⥤ Type v)ᵒᵖ}
    (s : Cocone (CostructuredArrow.proj (coyonedaOp C) X ⋙ uliftYoneda.{v}))
    (j : CostructuredArrow (coyonedaOp C) X) {d : C} (g : d ⟶ j.left) :
    uliftYonedaEquiv (s.ι.app (CostructuredArrow.mk ((coyonedaOp C).map g ≫ j.hom))) =
      (s.ι.app j).app (op d) (ULift.up g) := by
  rw [← s.w (CostructuredArrow.homMk g : CostructuredArrow.mk ((coyonedaOp C).map g ≫ j.hom) ⟶ j)]
  change uliftYonedaEquiv (uliftYoneda.map g ≫ s.ι.app j) = _
  rw [uliftYonedaEquiv_comp, uliftYonedaEquiv_uliftYoneda_map]

/-- `Hom_{(Set^C)^op}(z(−), X)` with the unit `restrictedUnit` is a pointwise left Kan extension of
`y` along `z`: it is `z†y` (「Kan拡張」 系 28 for `F = z`). -/
def restrictedIsPointwise :
    (LeftExtension.mk (Presheaf.restrictedULiftYoneda.{v} (coyonedaOp C))
      (restrictedUnit C)).IsPointwiseLeftKanExtension := fun X ↦
  { desc := fun s ↦
      { app := fun d ↦ ↾ fun g ↦ uliftYonedaEquiv (s.ι.app (CostructuredArrow.mk g.down))
        naturality := fun d d' φ ↦ by
          ext ⟨g⟩
          change uliftYonedaEquiv (s.ι.app (CostructuredArrow.mk ((coyonedaOp C).map φ.unop ≫ g))) =
            s.pt.map φ (uliftYonedaEquiv (s.ι.app (CostructuredArrow.mk g)))
          rw [uliftYonedaEquiv_naturality, ← s.w (CostructuredArrow.homMk φ.unop :
            CostructuredArrow.mk ((coyonedaOp C).map φ.unop ≫ g) ⟶ CostructuredArrow.mk g)]
          rfl }
    fac := fun s j ↦ by
      ext d ⟨g⟩
      exact uliftYonedaEquiv_cocone_ι C s j g
    uniq := fun s m hm ↦ by
      refine NatTrans.ext (funext fun d ↦ ?_)
      ext ⟨g⟩
      change m.app d (ULift.up g) = uliftYonedaEquiv (s.ι.app (CostructuredArrow.mk g))
      have e : uliftYonedaEquiv (((LeftExtension.mk _ (restrictedUnit C)).coconeAt X).ι.app
          (CostructuredArrow.mk g)) = ULift.up g := by
        change ULift.up ((coyonedaOp C).map (𝟙 d.unop) ≫ g) = ULift.up g
        rw [(coyonedaOp C).map_id, Category.id_comp]
      rw [← hm (CostructuredArrow.mk g), uliftYonedaEquiv_comp, e]
      rfl }

instance : (Presheaf.restrictedULiftYoneda.{v} (coyonedaOp C)).IsLeftKanExtension
    (restrictedUnit C) :=
  (restrictedIsPointwise C).isLeftKanExtension

/-- The universal adjunction `y†z ⊣ Hom(z−, −)` (「Kan拡張」 定理 45 for `F = z`). -/
def leftAdj : uliftYoneda.{v}.leftKanExtension (coyonedaOp C) ⊣
    Presheaf.restrictedULiftYoneda.{v} (coyonedaOp C) :=
  Presheaf.uliftYonedaAdjunction.{v} _ (uliftYoneda.{v}.leftKanExtensionUnit (coyonedaOp C))

/-- `Hom(z−, −) ≅ z†y`. -/
def restrictedIsoLeftKan : Presheaf.restrictedULiftYoneda.{v} (coyonedaOp C) ≅
    (coyonedaOp C).leftKanExtension uliftYoneda.{v} :=
  Functor.leftKanExtensionUnique _ (restrictedUnit C) _
    ((coyonedaOp C).leftKanExtensionUnit uliftYoneda.{v})

instance : IsIso (uliftYoneda.{v}.rightKanExtensionCounit (coyonedaOp C)) :=
  (uliftYoneda.{v}.isPointwiseRightKanExtensionOfIsRightKanExtension _
    (uliftYoneda.{v}.rightKanExtensionCounit (coyonedaOp C))).isIso_hom

/-- `y‡z ≅ y†z`: `y‡z` is a left adjoint (定理 1), so it preserves colimits, and `(y‡z) y ≅ z`
since `y` is fully faithful. -/
def rightKanIsoLeftKan : uliftYoneda.{v}.rightKanExtension (coyonedaOp C) ≅
    uliftYoneda.{v}.leftKanExtension (coyonedaOp C) :=
  have := (rightKanAdjunction (uliftYoneda.{v} (C := C))).leftAdjoint_preservesColimits
  Presheaf.uniqueExtensionAlongULiftYoneda _
    (asIso (uliftYoneda.{v}.rightKanExtensionCounit (coyonedaOp C))).symm

/-- `Hom(z−, −) ≅ z‡y`, by uniqueness of right adjoints. -/
def restrictedIsoRightKan : Presheaf.restrictedULiftYoneda.{v} (coyonedaOp C) ≅
    (coyonedaOp C).rightKanExtension uliftYoneda.{v} :=
  Adjunction.rightAdjointUniq (leftAdj C)
    ((rightKanAdjunction (uliftYoneda.{v} (C := C))).ofNatIsoLeft (rightKanIsoLeftKan C))

/-- `ALGD-C2-ISBELL-02` (定理 2, p.2).
For a small category `C`, the universal adjunctions give `y†z ⊣ z†y` and `y‡z ⊣ z‡y`, and
`y†z ≅ y‡z`, `z†y ≅ z‡y`. -/
theorem isbell_adjunctions :
    Nonempty (uliftYoneda.{v}.leftKanExtension (coyonedaOp C) ⊣
      (coyonedaOp C).leftKanExtension uliftYoneda.{v}) ∧
    Nonempty (uliftYoneda.{v}.rightKanExtension (coyonedaOp C) ⊣
      (coyonedaOp C).rightKanExtension uliftYoneda.{v}) ∧
    Nonempty (uliftYoneda.{v}.leftKanExtension (coyonedaOp C) ≅
      uliftYoneda.{v}.rightKanExtension (coyonedaOp C)) ∧
    Nonempty ((coyonedaOp C).leftKanExtension uliftYoneda.{v} ≅
      (coyonedaOp C).rightKanExtension uliftYoneda.{v}) :=
  ⟨⟨(leftAdj C).ofNatIsoRight (restrictedIsoLeftKan C)⟩, ⟨rightKanAdjunction _⟩,
    ⟨(rightKanIsoLeftKan C).symm⟩, ⟨(restrictedIsoLeftKan C).symm ≪≫ restrictedIsoRightKan C⟩⟩

/-- `O := y†z : Ĉ → (Set^C)^op`. -/
abbrev isbellO : (Cᵒᵖ ⥤ Type v) ⥤ (C ⥤ Type v)ᵒᵖ := uliftYoneda.{v}.leftKanExtension (coyonedaOp C)

/-- `Spec := z†y : (Set^C)^op → Ĉ`, the left Kan extension of `y` along `z`, as in the source.
It is isomorphic to the right Kan extension `z‡y` by 定理 2 (`isbell_adjunctions`). -/
abbrev isbellSpec : (C ⥤ Type v)ᵒᵖ ⥤ (Cᵒᵖ ⥤ Type v) :=
  (coyonedaOp C).leftKanExtension uliftYoneda.{v}

/-- `ALGD-C2-ISBELL-D02` (prose, p.2).
Isbell duality: the adjunction `O ⊣ Spec : Ĉ → (Set^C)^op` for `O := y†z` and `Spec := z†y`.
It is the universal adjunction `y†z ⊣ z†y` of 定理 2. -/
def isbellAdjunction : isbellO C ⊣ isbellSpec C :=
  (leftAdj C).ofNatIsoRight (restrictedIsoLeftKan C)

/-- `Hom_Ĉ(−, y(−)) ≅ O`: the first is `y‡z` (R02 for `F = y`), and `y‡z ≅ y†z` by 定理 2. -/
def restrictCoyonedaIsoO : restrictCoyoneda (uliftYoneda.{v} (C := C)) ≅ isbellO C :=
  (Functor.rightKanExtensionUnique _ (uliftYoneda.{v}.rightKanExtensionCounit (coyonedaOp C)) _
    (restrictCoyonedaCounit uliftYoneda.{v})).symm ≪≫ rightKanIsoLeftKan C

/-- `ALGD-C2-ISBELL-R03` (prose, p.2).
`O(P) ≅ Hom_Ĉ(P, y(−))` and `Spec(X) ≅ Hom_{(Set^C)^op}(z(−), X)`, naturally in `P` and `X`. -/
theorem isbellO_iso_and_isbellSpec_iso :
    Nonempty (isbellO C ≅ restrictCoyoneda (uliftYoneda.{v} (C := C))) ∧
    Nonempty (isbellSpec C ≅ Presheaf.restrictedULiftYoneda.{v} (coyonedaOp C)) :=
  ⟨⟨(restrictCoyonedaIsoO C).symm⟩, ⟨(restrictedIsoLeftKan C).symm⟩⟩

instance : IsIso (uliftYoneda.{v}.leftKanExtensionUnit (coyonedaOp C)) :=
  (uliftYoneda.{v}.isPointwiseLeftKanExtensionOfIsLeftKanExtension _
    (uliftYoneda.{v}.leftKanExtensionUnit (coyonedaOp C))).isIso_hom

instance : IsIso ((coyonedaOp C).rightKanExtensionCounit uliftYoneda.{v}) :=
  ((coyonedaOp C).isPointwiseRightKanExtensionOfIsRightKanExtension _
    ((coyonedaOp C).rightKanExtensionCounit uliftYoneda.{v})).isIso_hom

instance : IsIso (restrictedUnit C) := (restrictedIsPointwise C).isIso_hom

/-- `ALGD-C2-ISBELL-R04` (prose, p.2).
For `a ∈ C`, `O(y(a)) ≅ z(a)` and `Spec(z(a)) ≅ y(a)`, naturally in `a`. -/
theorem isbellO_yoneda_and_isbellSpec_z :
    Nonempty (uliftYoneda.{v} ⋙ isbellO C ≅ coyonedaOp C) ∧
    Nonempty (coyonedaOp C ⋙ isbellSpec C ≅ uliftYoneda.{v}) :=
  ⟨⟨(asIso (uliftYoneda.{v}.leftKanExtensionUnit (coyonedaOp C))).symm⟩,
    ⟨Functor.isoWhiskerLeft (coyonedaOp C) (restrictedIsoLeftKan C).symm ≪≫
      (asIso (restrictedUnit C)).symm⟩⟩

/-- The adjunction `Hom_Ĉ(−, y(−)) ⊣ z‡y` of 定理 1 for `F = y`, before any transport. -/
def restrictCoyonedaAdjunction : restrictCoyoneda (uliftYoneda.{v} (C := C)) ⊣
    (coyonedaOp C).rightKanExtension uliftYoneda.{v} :=
  isbellAdjunction' ((coyonedaOp C).isPointwiseRightKanExtensionOfIsRightKanExtension
    ((coyonedaOp C).rightKanExtension uliftYoneda.{v})
    ((coyonedaOp C).rightKanExtensionCounit uliftYoneda.{v}))

/-- The monad of `Hom_Ĉ(−, y(−)) ⊣ z‡y` is the codensity monad of `y`: `Hom_Ĉ(−, y(−))` is the
right Kan extension `y‡z` (R02), `z‡y ∘ z ≅ y` because `z` is fully faithful, and the unit at
`y(c)` is inverse to this isomorphism after `z‡y` of the counit of `y‡z`. -/
def codensityMonadIsoRestrictCoyoneda :
    (uliftYoneda.{v} (C := C)).codensityMonad ≅ (restrictCoyonedaAdjunction C).toMonad :=
  (restrictCoyonedaAdjunction C).codensityMonadIso (restrictCoyonedaCounit uliftYoneda.{v})
    (asIso ((coyonedaOp C).rightKanExtensionCounit uliftYoneda.{v})) _ _
    (isbellAdjunction'_unit_app_comp _)

/-- The codensity monad of `y` is isomorphic to the monad of Isbell duality `O ⊣ Spec`. Two
adjunctions with isomorphic left adjoints have isomorphic monads, and
`O ≅ Hom_Ĉ(−, y(−))` (R03). -/
def codensityMonadIsoIsbell :
    (uliftYoneda.{v} (C := C)).codensityMonad ≅ (isbellAdjunction C).toMonad :=
  codensityMonadIsoRestrictCoyoneda C ≪≫
    (restrictCoyonedaAdjunction C).toMonadIsoOfLeftIso (isbellAdjunction C)
      (restrictCoyonedaIsoO C)

/-- `ALGD-C2-ISBELL-03` (定理 3, p.2–3).
`y‡y ≅ Spec ∘ O`, and the monad given by the adjunction `O ⊣ Spec` coincides with the codensity
monad of `y`: the codensity monad, whose functor is `y‡y`, and the monad of `isbellAdjunction`,
whose functor is `Spec ∘ O`, are isomorphic as monads on `Ĉ`. The isomorphism of functors is the
one underlying the isomorphism of monads, so it commutes with the units and the
multiplications. -/
theorem codensity_iso :
    Nonempty (uliftYoneda.{v}.rightKanExtension uliftYoneda.{v} ≅ isbellO C ⋙ isbellSpec C) ∧
    Nonempty ((uliftYoneda.{v} (C := C)).codensityMonad ≅ (isbellAdjunction C).toMonad) :=
  ⟨⟨(monadToFunctor _).mapIso (codensityMonadIsoIsbell C)⟩, ⟨codensityMonadIsoIsbell C⟩⟩

end Duality

/-! ## Axiom audit

Each verified declaration depends only on `propext`, `Classical.choice` and `Quot.sound`. The
output is pinned with `#guard_msgs`, so `lake build` fails if it changes. -/

/-- info: 'ProjectEpisteme.AlgD.Isbell.coyonedaOp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms ProjectEpisteme.AlgD.Isbell.coyonedaOp

/-- info: 'ProjectEpisteme.AlgD.Isbell.coyonedaOp_hom_bijective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms ProjectEpisteme.AlgD.Isbell.coyonedaOp_hom_bijective

/-- info: 'ProjectEpisteme.AlgD.Isbell.restrictCoyonedaIsPointwise' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms ProjectEpisteme.AlgD.Isbell.restrictCoyonedaIsPointwise

/-- info: 'ProjectEpisteme.AlgD.Isbell.rightKanExtension_adjunction' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms ProjectEpisteme.AlgD.Isbell.rightKanExtension_adjunction

/-- info: 'ProjectEpisteme.AlgD.Isbell.isbell_adjunctions' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms ProjectEpisteme.AlgD.Isbell.isbell_adjunctions

/-- info: 'ProjectEpisteme.AlgD.Isbell.isbellAdjunction' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms ProjectEpisteme.AlgD.Isbell.isbellAdjunction

/-- info: 'ProjectEpisteme.AlgD.Isbell.isbellO_iso_and_isbellSpec_iso' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms ProjectEpisteme.AlgD.Isbell.isbellO_iso_and_isbellSpec_iso

/-- info: 'ProjectEpisteme.AlgD.Isbell.isbellO_yoneda_and_isbellSpec_z' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms ProjectEpisteme.AlgD.Isbell.isbellO_yoneda_and_isbellSpec_z

/-- info: 'ProjectEpisteme.AlgD.Isbell.codensity_iso' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms ProjectEpisteme.AlgD.Isbell.codensity_iso

end ProjectEpisteme.AlgD.Isbell

end
