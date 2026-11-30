/-
Copyright (c) 2026 Masahiko G. Yamada. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.CategoryTheory.Adjunction.Unique
public import Mathlib.CategoryTheory.Functor.KanExtension.AdjunctionPreserves
public import Mathlib.CategoryTheory.Monad.Adjunction

/-!
# The codensity monad of a functor

Library layer of the Category track. mathlib has no codensity monad at the pinned revision.

Let `G : C ⥤ D` and let `(T, ε)` be a right Kan extension of `G` along `G`, with counit
`ε : G ⋙ T ⟶ G`. Then `T` is a monad, the codensity monad of `G`:

* the unit `η : 𝟭 D ⟶ T` is the morphism with `η.app (G.obj c) ≫ ε.app c = 𝟙 (G.obj c)`;
* the multiplication `μ : T ⋙ T ⟶ T` is the morphism with
  `μ.app (G.obj c) ≫ ε.app c = T.map (ε.app c) ≫ ε.app c`.

## Main declarations

* `Functor.codensityMonadOf G T ε` is this monad, and `Functor.codensityMonad G` is the one on
  mathlib's chosen `G.rightKanExtension G`.
* `Functor.codensityMonadOfIso`: a monad whose functor is a right Kan extension of `G` along `G`,
  and whose unit and multiplication satisfy the two equations above, is isomorphic to the
  codensity monad. In particular the codensity monad does not depend on the Kan extension chosen.
* `Adjunction.toMonadIsoOfLeftIso`: adjunctions with isomorphic left adjoints give isomorphic
  monads.
* `Adjunction.codensityMonadIso`: if `L ⊣ R`, `L` is a right Kan extension of `Z` along `G`
  with counit `α`, and `e : Z ⋙ R ≅ G` satisfies
  `adj.unit.app (G.obj c) ≫ R.map (α.app c) ≫ e.hom.app c = 𝟙 (G.obj c)`, then the monad of the
  adjunction is isomorphic to the codensity monad of `G`.

This is a candidate for upstreaming.
-/

@[expose] public section

namespace CategoryTheory

universe v₁ v₂ v₃ u₁ u₂ u₃

variable {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D]
  {E : Type u₃} [Category.{v₃} E]

namespace Functor

section

variable (G : C ⥤ D) (T : D ⥤ D) (ε : G ⋙ T ⟶ G) [T.IsRightKanExtension ε]

/-- Two morphisms into a right Kan extension of `G` along `G` are equal when they agree after
composition with the counit at every object. -/
lemma hom_ext_of_isRightKanExtension_app {F : D ⥤ D} (γ₁ γ₂ : F ⟶ T)
    (h : ∀ c, γ₁.app (G.obj c) ≫ ε.app c = γ₂.app (G.obj c) ≫ ε.app c) : γ₁ = γ₂ :=
  T.hom_ext_of_isRightKanExtension ε γ₁ γ₂ (by ext c; exact h c)

/-- The unit of the codensity monad: the morphism `𝟭 D ⟶ T` induced by the identity of `G`. -/
noncomputable def codensityUnit : 𝟭 D ⟶ T :=
  T.liftOfIsRightKanExtension ε (𝟭 D) G.rightUnitor.hom

@[reassoc (attr := simp)]
lemma codensityUnit_app_comp (c : C) :
    (codensityUnit G T ε).app (G.obj c) ≫ ε.app c = 𝟙 (G.obj c) := by
  simp [codensityUnit]

/-- The multiplication of the codensity monad: the morphism `T ⋙ T ⟶ T` induced by the counit
applied twice. -/
noncomputable def codensityMul : T ⋙ T ⟶ T :=
  T.liftOfIsRightKanExtension ε (T ⋙ T) ((associator G T T).inv ≫ whiskerRight ε T ≫ ε)

@[reassoc (attr := simp)]
lemma codensityMul_app_comp (c : C) :
    (codensityMul G T ε).app (G.obj c) ≫ ε.app c = T.map (ε.app c) ≫ ε.app c := by
  simp [codensityMul]

/-- The codensity monad of `G` on a right Kan extension `(T, ε)` of `G` along `G`. -/
@[simps coe η μ]
noncomputable def codensityMonadOf : Monad D where
  toFunctor := T
  η := codensityUnit G T ε
  μ := codensityMul G T ε
  assoc X := by
    have h : whiskerRight (codensityMul G T ε) T ≫ codensityMul G T ε =
        (associator T T T).hom ≫ whiskerLeft T (codensityMul G T ε) ≫ codensityMul G T ε :=
      hom_ext_of_isRightKanExtension_app G T ε _ _ fun c ↦ by
        simp only [NatTrans.comp_app, whiskerRight_app, associator_hom_app, whiskerLeft_app,
          Category.assoc, Category.id_comp, codensityMul_app_comp]
        rw [← T.map_comp_assoc, codensityMul_app_comp, T.map_comp_assoc,
          ← (codensityMul G T ε).naturality_assoc, codensityMul_app_comp]
        rfl
    simpa using congr_app h X
  left_unit X := by
    have h : whiskerLeft T (codensityUnit G T ε) ≫ codensityMul G T ε = T.rightUnitor.hom :=
      hom_ext_of_isRightKanExtension_app G T ε _ _ fun c ↦ by
        simp only [NatTrans.comp_app, whiskerLeft_app, rightUnitor_hom_app, Category.assoc,
          codensityMul_app_comp]
        rw [← (codensityUnit G T ε).naturality_assoc, codensityUnit_app_comp]
        simp
    simpa using congr_app h X
  right_unit X := by
    have h : whiskerRight (codensityUnit G T ε) T ≫ codensityMul G T ε = T.leftUnitor.hom :=
      hom_ext_of_isRightKanExtension_app G T ε _ _ fun c ↦ by
        simp only [NatTrans.comp_app, whiskerRight_app, leftUnitor_hom_app, Category.assoc,
          codensityMul_app_comp]
        rw [← T.map_comp_assoc, codensityUnit_app_comp]
        simp
    simpa using congr_app h X

/-- A monad `M` is isomorphic to the codensity monad of `G` when its functor is a right Kan
extension of `G` along `G` with a counit `ε'` for which the unit and the multiplication of `M`
satisfy the equations that define those of the codensity monad. -/
noncomputable def codensityMonadOfIso (M : Monad D) (ε' : G ⋙ M.toFunctor ⟶ G)
    [M.toFunctor.IsRightKanExtension ε']
    (hη : ∀ c, M.η.app (G.obj c) ≫ ε'.app c = 𝟙 (G.obj c))
    (hμ : ∀ c, M.μ.app (G.obj c) ≫ ε'.app c = M.map (ε'.app c) ≫ ε'.app c) :
    codensityMonadOf G T ε ≅ M :=
  have fac : ∀ c, (T.rightKanExtensionUnique ε M.toFunctor ε').hom.app (G.obj c) ≫ ε'.app c =
      ε.app c := fun c ↦ by simp
  MonadIso.mk (T.rightKanExtensionUnique ε M.toFunctor ε')
    (fun X ↦ by
      have h : codensityUnit G T ε ≫ (T.rightKanExtensionUnique ε M.toFunctor ε').hom = M.η :=
        hom_ext_of_isRightKanExtension_app G M.toFunctor ε' _ _ fun c ↦ by
          rw [NatTrans.comp_app, Category.assoc, fac, codensityUnit_app_comp, hη]
      exact congr_app h X)
    (fun X ↦ by
      have h : codensityMul G T ε ≫ (T.rightKanExtensionUnique ε M.toFunctor ε').hom =
          (whiskerRight (T.rightKanExtensionUnique ε M.toFunctor ε').hom T ≫
            whiskerLeft M.toFunctor (T.rightKanExtensionUnique ε M.toFunctor ε').hom) ≫ M.μ :=
        hom_ext_of_isRightKanExtension_app G M.toFunctor ε' _ _ fun c ↦ by
          simp only [NatTrans.comp_app, whiskerRight_app, whiskerLeft_app, Category.assoc]
          rw [fac, codensityMul_app_comp, hμ,
            ← (T.rightKanExtensionUnique ε M.toFunctor ε').hom.naturality_assoc, fac,
            ← T.map_comp_assoc, fac]
      exact congr_app h X)

variable [G.HasRightKanExtension G]

/-- The codensity monad of `G`, on mathlib's chosen right Kan extension of `G` along `G`. -/
noncomputable abbrev codensityMonad : Monad D :=
  codensityMonadOf G (G.rightKanExtension G) (G.rightKanExtensionCounit G)

end

end Functor

namespace Adjunction

/-- Transporting an adjunction along an isomorphism of left adjoints does not change its monad,
up to isomorphism. -/
noncomputable def toMonadIsoOfNatIsoLeft {L L' : D ⥤ E} {R : E ⥤ D} (adj : L ⊣ R)
    (i : L ≅ L') : adj.toMonad ≅ (adj.ofNatIsoLeft i).toMonad :=
  MonadIso.mk (Functor.isoWhiskerRight i R) (fun _ ↦ rfl)
    (fun X ↦ by
      change R.map (adj.counit.app (L.obj X)) ≫ R.map (i.hom.app X) =
        (R.map (L.map (R.map (i.hom.app X))) ≫ R.map (i.hom.app (R.obj (L'.obj X)))) ≫
          R.map (i.inv.app (R.obj (L'.obj X)) ≫ adj.counit.app (L'.obj X))
      rw [← R.map_comp, ← R.map_comp, ← R.map_comp, Category.assoc,
        Iso.hom_inv_id_app_assoc]
      exact congrArg R.map (adj.counit_naturality (i.hom.app X)).symm)

/-- Two adjunctions with the same left adjoint give isomorphic monads. -/
noncomputable def toMonadIsoOfRightAdjointUniq {L : D ⥤ E} {R R' : E ⥤ D} (adj : L ⊣ R)
    (adj' : L ⊣ R') : adj.toMonad ≅ adj'.toMonad :=
  MonadIso.mk (Functor.isoWhiskerLeft L (adj.rightAdjointUniq adj'))
    (fun X ↦ unit_rightAdjointUniq_hom_app adj adj' X)
    (fun X ↦ by
      change R.map (adj.counit.app (L.obj X)) ≫ (adj.rightAdjointUniq adj').hom.app (L.obj X) =
        (R.map (L.map ((adj.rightAdjointUniq adj').hom.app (L.obj X))) ≫
          (adj.rightAdjointUniq adj').hom.app (L.obj (R'.obj (L.obj X)))) ≫
            R'.map (adj'.counit.app (L.obj X))
      have nat := (adj.rightAdjointUniq adj').hom.naturality (adj'.counit.app (L.obj X))
      rw [← rightAdjointUniq_hom_app_counit adj adj' (L.obj X), R.map_comp, Category.assoc,
        Category.assoc]
      exact congrArg (R.map (L.map ((adj.rightAdjointUniq adj').hom.app (L.obj X))) ≫ ·) nat)

/-- Adjunctions with isomorphic left adjoints give isomorphic monads. -/
noncomputable def toMonadIsoOfLeftIso {L L' : D ⥤ E} {R R' : E ⥤ D} (adj : L ⊣ R)
    (adj' : L' ⊣ R') (i : L ≅ L') : adj.toMonad ≅ adj'.toMonad :=
  adj.toMonadIsoOfNatIsoLeft i ≪≫ (adj.ofNatIsoLeft i).toMonadIsoOfRightAdjointUniq adj'

section Codensity

variable {G : C ⥤ D} {Z : C ⥤ E} {L : D ⥤ E} {R : E ⥤ D} (adj : L ⊣ R) (α : G ⋙ L ⟶ Z)
  (e : Z ⋙ R ≅ G)

/-- For `L ⊣ R` with `L` a right Kan extension of `Z` along `G` and `Z ⋙ R ≅ G`, the counit
that exhibits `L ⋙ R` as a right Kan extension of `G` along `G`. -/
def codensityCounit (_ : L ⊣ R) : G ⋙ L ⋙ R ⟶ G :=
  (Functor.associator G L R).inv ≫ Functor.whiskerRight α R ≫ e.hom

@[simp]
lemma codensityCounit_app (c : C) :
    (codensityCounit α e adj).app c = R.map (α.app c) ≫ e.hom.app c := by
  simp [codensityCounit]

/-- A right adjoint preserves right Kan extensions, so `L ⋙ R` is a right Kan extension of
`Z ⋙ R ≅ G` along `G`. -/
lemma isRightKanExtension_codensityCounit [L.IsRightKanExtension α] :
    (L ⋙ R).IsRightKanExtension (codensityCounit α e adj) := by
  have := adj.isRightAdjoint
  exact (Functor.isRightKanExtension_iff_of_iso₂
    ((Functor.associator G L R).inv ≫ Functor.whiskerRight α R) (codensityCounit α e adj) e
    (Iso.refl _) (by simp [codensityCounit])).1 inferInstance

/-- If `adj.unit.app (G.obj c) ≫ R.map (α.app c)` is inverse to `e.hom.app c`, then the counit
of the adjunction at `Z.obj c` is `L.map (e.hom.app c) ≫ α.app c`. -/
lemma counit_app_eq_of_unit_comp
    (h : ∀ c, adj.unit.app (G.obj c) ≫ R.map (α.app c) ≫ e.hom.app c = 𝟙 (G.obj c)) (c : C) :
    adj.counit.app (Z.obj c) = L.map (e.hom.app c) ≫ α.app c := by
  have h' : adj.unit.app (G.obj c) ≫ R.map (α.app c) = e.inv.app c := by
    rw [← cancel_mono (e.hom.app c), Category.assoc, h, Iso.inv_hom_id_app]
  have nat : adj.unit.app (R.obj (Z.obj c)) ≫ R.map (L.map (e.hom.app c)) =
      e.hom.app c ≫ adj.unit.app (G.obj c) := adj.unit_naturality (e.hom.app c)
  apply (adj.homEquiv _ _).injective
  rw [adj.homEquiv_unit, adj.homEquiv_unit, R.map_comp, reassoc_of% nat, h']
  simp

/-- The monad of an adjunction `L ⊣ R` is isomorphic to the codensity monad of `G` when `L` is
a right Kan extension of `Z` along `G` with counit `α`, and `e : Z ⋙ R ≅ G` is inverse to the
composite of the unit and `R.map α` at every object. The codensity monad may be taken on any
right Kan extension `(T, ε)` of `G` along `G`. -/
noncomputable def codensityMonadIso [L.IsRightKanExtension α] (T : D ⥤ D) (ε : G ⋙ T ⟶ G)
    [T.IsRightKanExtension ε]
    (h : ∀ c, adj.unit.app (G.obj c) ≫ R.map (α.app c) ≫ e.hom.app c = 𝟙 (G.obj c)) :
    G.codensityMonadOf T ε ≅ adj.toMonad :=
  have : adj.toMonad.toFunctor.IsRightKanExtension (codensityCounit α e adj) :=
    isRightKanExtension_codensityCounit adj α e
  Functor.codensityMonadOfIso G T ε adj.toMonad (codensityCounit α e adj)
    (fun c ↦ by
      change adj.unit.app (G.obj c) ≫ (codensityCounit α e adj).app c = 𝟙 (G.obj c)
      rw [codensityCounit_app]
      exact h c)
    (fun c ↦ by
      have key : adj.counit.app (L.obj (G.obj c)) ≫ α.app c =
          L.map (R.map (α.app c) ≫ e.hom.app c) ≫ α.app c := by
        rw [L.map_comp, Category.assoc, ← counit_app_eq_of_unit_comp adj α e h c]
        exact (adj.counit_naturality (α.app c)).symm
      change R.map (adj.counit.app (L.obj (G.obj c))) ≫ (codensityCounit α e adj).app c =
        R.map (L.map ((codensityCounit α e adj).app c)) ≫ (codensityCounit α e adj).app c
      rw [codensityCounit_app, ← R.map_comp_assoc, key, R.map_comp_assoc])

end Codensity

end Adjunction

end CategoryTheory
