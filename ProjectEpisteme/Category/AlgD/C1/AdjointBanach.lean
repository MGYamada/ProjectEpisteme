/-
Copyright (c) 2026 Masahiko G. Yamada. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.Normed.Lp.lpSpace
public import Mathlib.Analysis.Normed.Operator.Basic
public import Mathlib.Analysis.RCLike.Basic
public import Mathlib.CategoryTheory.Adjunction.Basic
public import Mathlib.CategoryTheory.Types.Basic

/-!
# alg-d, Chapter 1: 随伴関手, 例 55 (the unit-ball functor on Banach spaces)

Source: alg-d, 「全ての概念はKan拡張である」, Chapter 1, `adjoint.pdf`
(<https://alg-d.com/math/kan_extension/adjoint.pdf>), printed date 2026-06-29,
SHA-256 `8b0c83b4b42c888fa87737d0e7cb32205a7ba62463f3a4e90fff083d4d5ede95`,
retrieved 2026-11-26, 例 55. Ledger: `docs/ledger/algd/C1-ADJOINT.md`.

The source lists, without proof, that the unit-ball functor `B : Ban₁ → Set` on the category of
Banach spaces and linear contractions has a left adjoint. This module is separate from
`ProjectEpisteme.Category.AlgD.C1.Adjoint` so that the categorical module does not import
analysis. The pinned mathlib has no category of Banach spaces, so `Ban₁` is defined here.

## Conventions

* Scalars. The source does not name the scalar field. Here it is a parameter `𝕜 : Type` with
  `[RCLike 𝕜]`, which covers `ℝ` and `ℂ`. The field is in `Type` because `ℝ` and `ℂ` are; the
  Banach spaces and the sets are in an arbitrary universe `u`, and `ℓ¹(X, 𝕜)` is in `Type u` for
  `X : Type u`. Hence `B : Ban₁.{u} 𝕜 ⥤ Type u` and its left adjoint `Type u ⥤ Ban₁.{u} 𝕜`.
* Objects of `Ban₁ 𝕜` are complete normed `𝕜`-vector spaces. In particular the norm is a norm,
  not a seminorm.
* A linear contraction is a `𝕜`-linear map `T` with `‖T x‖ ≤ ‖x‖` for all `x`. Continuity is a
  consequence, and `Ban₁.homEquivOpNormLeOne` identifies these maps with the continuous linear
  maps of operator norm at most `1`.
* The source says "unit ball" without saying open or closed. Here `B E` is the closed unit ball
  `{x : E // ‖x‖ ≤ 1}`, as a type, and `B T` is the restriction of `T`. (A product of infinitely
  many nonzero spaces in `Ban₁` is the space of bounded families with the supremum norm. Its open
  unit ball is smaller than the product of the open unit balls, so the open-ball functor is not a
  right adjoint. This remark is not formalized.)
* The left adjoint sends a set `X` to `ℓ¹(X, 𝕜)`, mathlib's `lp (fun _ : X ↦ 𝕜) 1`, and a map
  `h : X → Y` to the contraction with `δ_x ↦ δ_{h x}`. The unit is `x ↦ δ_x`, and the hom-set
  bijection sends a contraction `g : ℓ¹(X) → E` to `x ↦ g δ_x`, with inverse
  `φ ↦ (f ↦ ∑ₓ f x • φ x)`.
* The constructions are noncomputable. `δ_x` uses classical decidable equality on `X`.
* The source composes as `g ∘ f`; mathlib writes `f ≫ g`.
-/

@[expose] public section

namespace ProjectEpisteme.AlgD.Adjoint.Ex55

open CategoryTheory
open scoped lp

universe u

/-! ## The category `Ban₁` and the unit-ball functor -/

/-- A Banach space over `𝕜`: a complete normed `𝕜`-vector space, in the universe `u`. -/
structure Ban₁ (𝕜 : Type) [RCLike 𝕜] : Type (u + 1) where
  /-- The underlying type. -/
  carrier : Type u
  [normedAddCommGroup : NormedAddCommGroup carrier]
  [normedSpace : NormedSpace 𝕜 carrier]
  [completeSpace : CompleteSpace carrier]

namespace Ban₁

variable {𝕜 : Type} [RCLike 𝕜]

instance : CoeSort (Ban₁.{u} 𝕜) (Type u) :=
  ⟨Ban₁.carrier⟩

attribute [instance] normedAddCommGroup normedSpace completeSpace

/-- A linear contraction `E → F`: a `𝕜`-linear map that does not increase the norm. -/
@[ext]
structure Hom (E F : Ban₁.{u} 𝕜) : Type u where
  /-- The underlying linear map. -/
  toLinearMap : E →ₗ[𝕜] F
  /-- The map does not increase the norm. -/
  norm_map_le : ∀ x : E, ‖toLinearMap x‖ ≤ ‖x‖

instance : Category.{u} (Ban₁.{u} 𝕜) where
  Hom := Hom
  id E := ⟨LinearMap.id, fun _ ↦ le_rfl⟩
  comp f g := ⟨g.toLinearMap ∘ₗ f.toLinearMap, fun x ↦
    (g.norm_map_le (f.toLinearMap x)).trans (f.norm_map_le x)⟩

@[ext]
theorem hom_ext {E F : Ban₁.{u} 𝕜} {f g : E ⟶ F} (h : f.toLinearMap = g.toLinearMap) : f = g :=
  Hom.ext h

@[simp]
theorem id_toLinearMap (E : Ban₁.{u} 𝕜) : Hom.toLinearMap (𝟙 E) = LinearMap.id :=
  rfl

@[simp]
theorem comp_toLinearMap {E F G : Ban₁.{u} 𝕜} (f : E ⟶ F) (g : F ⟶ G) :
    (f ≫ g).toLinearMap = g.toLinearMap ∘ₗ f.toLinearMap :=
  rfl

/-- Linear contractions are the continuous linear maps of operator norm at most `1`. -/
noncomputable def homEquivOpNormLeOne (E F : Ban₁.{u} 𝕜) :
    (E ⟶ F) ≃ {T : E →L[𝕜] F // ‖T‖ ≤ 1} where
  toFun f := ⟨f.toLinearMap.mkContinuous 1 fun x ↦ by simpa using f.norm_map_le x,
    LinearMap.mkContinuous_norm_le _ zero_le_one _⟩
  invFun T := ⟨T.1, fun x ↦ by simpa using T.1.le_of_opNorm_le T.2 x⟩
  left_inv _ := rfl
  right_inv _ := rfl

end Ban₁

variable (𝕜 : Type) [RCLike 𝕜]

/-- The unit-ball functor `B : Ban₁ → Set`: a Banach space goes to its closed unit ball and a
linear contraction to its restriction. -/
def unitBall : Ban₁.{u} 𝕜 ⥤ Type u where
  obj E := {x : E // ‖x‖ ≤ 1}
  map f := TypeCat.ofHom fun x ↦ ⟨f.toLinearMap x.1, (f.norm_map_le x.1).trans x.2⟩

/-! ## `ℓ¹(X)` and the extension of a map into the unit ball -/

section Analysis

variable {𝕜} {X : Type u} {E : Type u} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [CompleteSpace E]

variable (𝕜) in
/-- The unit vector `δ_x ∈ ℓ¹(X)`: the function with value `1` at `x` and `0` elsewhere. It is
mathlib's `lp.single 1 x 1` for the classical decidable equality on `X`; `dirac_eq_single` states
the same for any other instance. -/
noncomputable def dirac (x : X) : ℓ¹(X, 𝕜) :=
  letI := Classical.decEq X
  lp.single 1 x (1 : 𝕜)

theorem dirac_eq_single [DecidableEq X] (x : X) : dirac 𝕜 x = lp.single 1 x (1 : 𝕜) := by
  unfold dirac
  congr!

theorem norm_dirac (x : X) : ‖dirac 𝕜 x‖ = 1 := by
  classical
  rw [dirac_eq_single, lp.norm_single one_pos, norm_one]

/-- The `ℓ¹` norm is the sum of the absolute values. -/
theorem hasSum_norm (f : ℓ¹(X, 𝕜)) : HasSum (fun x ↦ ‖f x‖) ‖f‖ := by
  simpa using lp.hasSum_norm (by simp) f

omit [CompleteSpace E] in
theorem norm_smul_le_norm (f : ℓ¹(X, 𝕜)) (φ : X → E) (hφ : ∀ x, ‖φ x‖ ≤ 1) (x : X) :
    ‖f x • φ x‖ ≤ ‖f x‖ := by
  rw [norm_smul]
  exact mul_le_of_le_one_right (norm_nonneg _) (hφ x)

theorem summable_smul (f : ℓ¹(X, 𝕜)) (φ : X → E) (hφ : ∀ x, ‖φ x‖ ≤ 1) :
    Summable fun x ↦ f x • φ x :=
  .of_norm_bounded (hasSum_norm f).summable (norm_smul_le_norm f φ hφ)

/-- The linear extension `f ↦ ∑ₓ f x • φ x` of a map `φ` from `X` into the closed unit ball. The
sum converges absolutely, since `‖f x • φ x‖ ≤ ‖f x‖`, and `E` is complete. -/
noncomputable def extend (φ : X → E) (hφ : ∀ x, ‖φ x‖ ≤ 1) : ℓ¹(X, 𝕜) →ₗ[𝕜] E where
  toFun f := ∑' x, f x • φ x
  map_add' f g := by
    simp only [lp.coeFn_add, Pi.add_apply, add_smul]
    exact (summable_smul f φ hφ).tsum_add (summable_smul g φ hφ)
  map_smul' c f := by
    simp only [lp.coeFn_smul, Pi.smul_apply, smul_assoc, RingHom.id_apply]
    exact (summable_smul f φ hφ).tsum_const_smul c

theorem extend_apply (φ : X → E) (hφ : ∀ x, ‖φ x‖ ≤ 1) (f : ℓ¹(X, 𝕜)) :
    extend φ hφ f = ∑' x, f x • φ x :=
  rfl

/-- The extension is a contraction, by the triangle inequality. -/
theorem norm_extend_le (φ : X → E) (hφ : ∀ x, ‖φ x‖ ≤ 1) (f : ℓ¹(X, 𝕜)) :
    ‖extend φ hφ f‖ ≤ ‖f‖ :=
  tsum_of_norm_bounded (hasSum_norm f) (norm_smul_le_norm f φ hφ)

/-- The extension takes the value `φ x` at `δ_x`. -/
theorem extend_dirac (φ : X → E) (hφ : ∀ x, ‖φ x‖ ≤ 1) (x : X) :
    extend φ hφ (dirac 𝕜 x) = φ x := by
  classical
  rw [extend_apply, tsum_eq_single x fun y hy ↦ by
    rw [dirac_eq_single, lp.single_apply_ne _ _ _ hy, zero_smul],
    dirac_eq_single, lp.single_apply_self, one_smul]

omit [CompleteSpace E] in
/-- A linear contraction on `ℓ¹(X)` is determined by its values at the `δ_x`: the finite sums of
the `f x • δ_x` converge to `f`, and a contraction is continuous. -/
theorem apply_eq_tsum (g : ℓ¹(X, 𝕜) →ₗ[𝕜] E) (hg : ∀ f, ‖g f‖ ≤ ‖f‖) (f : ℓ¹(X, 𝕜)) :
    g f = ∑' x, f x • g (dirac 𝕜 x) := by
  classical
  have hcont : Continuous g :=
    AddMonoidHomClass.continuous_of_bound g 1 fun f ↦ by simpa using hg f
  have h := (lp.hasSum_single (E := fun _ : X ↦ 𝕜) (p := 1) ENNReal.one_ne_top f).map g hcont
  rw [← h.tsum_eq]
  refine tsum_congr fun x ↦ ?_
  rw [Function.comp_apply, dirac_eq_single, ← map_smul, ← lp.single_smul, smul_eq_mul, mul_one]

end Analysis

/-! ## The adjunction -/

/-- `ℓ¹(X)`, the Banach space of absolutely summable families of scalars indexed by `X`. -/
noncomputable abbrev ell1 (X : Type u) : Ban₁.{u} 𝕜 :=
  ⟨ℓ¹(X, 𝕜)⟩

/-- The unit `η_X : X → B(ℓ¹(X))`, `x ↦ δ_x`. -/
noncomputable def ell1Unit (X : Type u) : X ⟶ (unitBall.{u} 𝕜).obj (ell1 𝕜 X) :=
  TypeCat.ofHom fun x ↦ ⟨dirac 𝕜 x, (norm_dirac x).le⟩

variable {𝕜}

/-- The contraction `ℓ¹(X) → E`, `f ↦ ∑ₓ f x • φ x`, that extends a map `φ : X → B(E)`. -/
noncomputable def ell1Lift {X : Type u} {E : Ban₁.{u} 𝕜} (φ : X ⟶ (unitBall.{u} 𝕜).obj E) :
    ell1 𝕜 X ⟶ E :=
  ⟨extend (fun x ↦ (φ x).1) fun x ↦ (φ x).2, norm_extend_le _ _⟩

theorem ell1Lift_dirac {X : Type u} {E : Ban₁.{u} 𝕜} (φ : X ⟶ (unitBall.{u} 𝕜).obj E) (x : X) :
    (ell1Lift φ).toLinearMap (dirac 𝕜 x) = (φ x).1 :=
  extend_dirac (fun x ↦ (φ x).1) (fun x ↦ (φ x).2) x

/-- Two linear contractions on `ℓ¹(X)` that agree at every `δ_x` are equal. -/
theorem ell1_hom_ext {X : Type u} {E : Ban₁.{u} 𝕜} {g g' : ell1 𝕜 X ⟶ E}
    (h : ∀ x, g.toLinearMap (dirac 𝕜 x) = g'.toLinearMap (dirac 𝕜 x)) : g = g' :=
  Ban₁.hom_ext <| LinearMap.ext fun f ↦ by
    rw [apply_eq_tsum g.toLinearMap g.norm_map_le, apply_eq_tsum g'.toLinearMap g'.norm_map_le]
    exact tsum_congr fun x ↦ by rw [h x]

/-- The universal property of `η_X : X → B(ℓ¹(X))`: every map `φ` from `X` into the closed unit
ball of a Banach space `E` factors as `B(g) ∘ η_X` for a unique linear contraction
`g : ℓ¹(X) → E`. -/
theorem ell1Unit_universal {X : Type u} {E : Ban₁.{u} 𝕜} (φ : X ⟶ (unitBall.{u} 𝕜).obj E) :
    ∃! g : ell1 𝕜 X ⟶ E, ell1Unit 𝕜 X ≫ (unitBall.{u} 𝕜).map g = φ := by
  refine ⟨ell1Lift φ, ?_, fun g hg ↦ ell1_hom_ext fun x ↦ ?_⟩
  · ext x
    exact Subtype.ext (ell1Lift_dirac φ x)
  · rw [ell1Lift_dirac, ← hg]
    rfl

/-- The bijection `Hom(ℓ¹(X), E) ≅ Hom(X, B(E))`, `g ↦ B(g) ∘ η_X`: a contraction goes to its
values at the `δ_x`, and the inverse is `ell1Lift`. -/
noncomputable def ell1HomEquiv (X : Type u) (E : Ban₁.{u} 𝕜) :
    (ell1 𝕜 X ⟶ E) ≃ (X ⟶ (unitBall.{u} 𝕜).obj E) where
  toFun g := ell1Unit 𝕜 X ≫ (unitBall.{u} 𝕜).map g
  invFun φ := ell1Lift φ
  left_inv g := ell1_hom_ext fun x ↦ ell1Lift_dirac _ x
  right_inv φ := by
    ext x
    exact Subtype.ext (ell1Lift_dirac φ x)

variable (𝕜)

/-- The functor `X ↦ ℓ¹(X)`. A map `h : X → Y` goes to the contraction with `δ_x ↦ δ_{h x}`. -/
noncomputable def ell1Functor : Type u ⥤ Ban₁.{u} 𝕜 where
  obj X := ell1 𝕜 X
  map {_ Y} h := ell1Lift (h ≫ ell1Unit 𝕜 Y)
  map_id X := ell1_hom_ext fun x ↦ ell1Lift_dirac _ x
  map_comp {_ _ Z} h k := ell1_hom_ext fun x ↦ by
    rw [ell1Lift_dirac, Ban₁.comp_toLinearMap, LinearMap.comp_apply, ell1Lift_dirac]
    exact (ell1Lift_dirac (k ≫ ell1Unit 𝕜 Z) (h x)).symm

/-- The functor `ℓ¹` sends `h : X → Y` to the contraction with `δ_x ↦ δ_{h x}`. -/
theorem ell1Functor_map_dirac {X Y : Type u} (h : X ⟶ Y) (x : X) :
    ((ell1Functor.{u} 𝕜).map h).toLinearMap (dirac 𝕜 x) = dirac 𝕜 (h x) :=
  ell1Lift_dirac (h ≫ ell1Unit 𝕜 Y) x

/-- The adjunction `ℓ¹ ⊣ B`, with hom-set bijection `ell1HomEquiv`. -/
noncomputable def ell1Adjunction : ell1Functor.{u} 𝕜 ⊣ unitBall.{u} 𝕜 :=
  Adjunction.mkOfHomEquiv
    { homEquiv := ell1HomEquiv
      homEquiv_naturality_left_symm := fun {_ _ _} h φ ↦ ell1_hom_ext fun x ↦ by
        change (ell1Lift (h ≫ φ)).toLinearMap (dirac 𝕜 x) =
          (ell1Lift φ).toLinearMap ((ell1Lift (h ≫ ell1Unit 𝕜 _)).toLinearMap (dirac 𝕜 x))
        rw [ell1Lift_dirac, ell1Lift_dirac]
        exact (ell1Lift_dirac φ (h x)).symm
      homEquiv_naturality_right := fun _ _ ↦ rfl }

/-- The hom-set bijection of `ell1Adjunction` is `ell1HomEquiv`. -/
theorem ell1Adjunction_homEquiv (X : Type u) (E : Ban₁.{u} 𝕜) :
    (ell1Adjunction.{u} 𝕜).homEquiv X E = ell1HomEquiv X E :=
  congrFun (congrFun (Adjunction.mkOfHomEquiv_homEquiv _) X) E

/-- The unit of `ell1Adjunction` at `X` is `x ↦ δ_x`. -/
theorem ell1Adjunction_unit_app (X : Type u) :
    (ell1Adjunction.{u} 𝕜).unit.app X = ell1Unit 𝕜 X := by
  ext x
  rfl

/-- `ALGD-C1-ADJOINT-55` (例 55, p.38).
For the category `Ban₁` of Banach spaces and linear contractions, the unit-ball functor
`B : Ban₁ → Set` has a left adjoint. The left adjoint is `X ↦ ℓ¹(X)` and the unit is `x ↦ δ_x`.
Scalars are `ℝ` or `ℂ` (`RCLike 𝕜`) and the unit ball is closed; see the module docstring. -/
theorem unitBall_isRightAdjoint :
    (unitBall.{u} 𝕜).IsRightAdjoint ∧
      ∃ adj : ell1Functor.{u} 𝕜 ⊣ unitBall.{u} 𝕜, ∀ X : Type u, adj.unit.app X = ell1Unit 𝕜 X :=
  ⟨⟨_, ⟨ell1Adjunction 𝕜⟩⟩, ell1Adjunction 𝕜, ell1Adjunction_unit_app 𝕜⟩

/-! ## Axiom audit

The verified declaration depends only on `propext`, `Classical.choice` and `Quot.sound`. The
output is pinned with `#guard_msgs`, so `lake build` fails if it changes. -/

/-- info: 'ProjectEpisteme.AlgD.Adjoint.Ex55.unitBall_isRightAdjoint' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ProjectEpisteme.AlgD.Adjoint.Ex55.unitBall_isRightAdjoint

end ProjectEpisteme.AlgD.Adjoint.Ex55
