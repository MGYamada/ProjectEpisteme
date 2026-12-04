/-
Copyright (c) 2026 Masahiko G. Yamada. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Algebra.Homology.ShortComplex.Abelian
public import Mathlib.Algebra.Homology.ShortComplex.ShortExact
public import Mathlib.Algebra.Homology.ShortComplex.SnakeLemma
public import Mathlib.CategoryTheory.Abelian.Injective.Resolution
public import Mathlib.CategoryTheory.Preadditive.Injective.Preserves

/-!
# The horseshoe lemma, as an injective resolution in the category of short complexes

Library layer of the Abelian track: the first step of the proof that the right derived functors
of an additive functor form a cohomological functor.

Source: A. Grothendieck, "Sur quelques points d'algèbre homologique", Tôhoku Math. J. 9 (1957),
in the English translation of M. Barr, "Some aspects of homological algebra", §2.3, p. 24. The
source defines `RⁱF(A) = Hⁱ(F(C(A)))` for an injective resolution `C(A)` of `A` and says that the
theory of derived functors is developed as in Cartan–Eilenberg, Chapter V. The step formalized
here is the one that theory uses to get the connecting morphisms: a short exact sequence
`0 ⟶ A′ ⟶ A ⟶ A″ ⟶ 0` has injective resolutions that form a short exact sequence of complexes
which splits in every degree (the horseshoe lemma).

## Method

For an abelian category `C`, mathlib makes `ShortComplex C` an abelian category, in which limits
and colimits are computed on the three objects. A short exact sequence of injective resolutions
is then one object: an injective resolution, in `ShortComplex C`, of the short complex
`S = (A′ ⟶ A ⟶ A″)` whose terms are short exact. This file constructs one
(`Horseshoe.resolution`), and `ProjectEpisteme/Abelian/RightDerived/ShortExactResolution.lean`
uses mathlib's `InjectiveResolution.desc` in `ShortComplex C` to lift a morphism of short exact
sequences to such resolutions.

* A split short complex `I ⟶ M ⟶ J` with `I` and `J` injective is an injective object of
  `ShortComplex C` (`injective_shortComplex_of_splitting`): a morphism `T ⟶ (I ⟶ M ⟶ J)` is
  a pair of morphisms `T.X₂ ⟶ I` and `T.X₃ ⟶ J`.
* The three objects of an injective object of `ShortComplex C` are injective
  (`preservesInjectiveObjects_π₁`, `preservesInjectiveObjects_π₂`,
  `preservesInjectiveObjects_π₃`).
* Every short complex `S` maps to the split short complex
  `Horseshoe.under S = (I ⟶ I ⊞ J ⟶ J)`, where `S.X₂ ⟶ I` and `S.X₃ ⟶ J` are the chosen
  monomorphisms into injective objects (`Horseshoe.ι`). The morphism is a monomorphism when
  `S.f` is one, and its cokernel is short exact when `S` is (`shortExact_cokernel`, by the
  snake lemma).
* Iterating on the cokernels gives the complex `Horseshoe.cocomplex S` and, for a short exact
  `S`, the resolution `Horseshoe.resolution`.

## Size, choice and computability

The objects and the morphisms of `C` are in separate universes. `Horseshoe.under`,
`Horseshoe.ι`, `Horseshoe.syzygy`, `Horseshoe.cocomplex`, `Horseshoe.resolutionι` and
`Horseshoe.resolution` are noncomputable: they use the injective objects `Injective.under`
chosen by `EnoughInjectives C`, and mathlib's chosen biproducts and cokernels, so they depend on
`Classical.choice`.
-/

@[expose] public section

namespace ProjectEpisteme

open CategoryTheory Category Limits

universe v u

variable {C : Type u} [Category.{v} C] [Abelian C]

/-- A morphism of short complexes in an abelian category is a monomorphism when its three
components are monomorphisms. -/
theorem shortComplex_mono_of_mono_τ {S T : ShortComplex C} (φ : S ⟶ T) [Mono φ.τ₁] [Mono φ.τ₂]
    [Mono φ.τ₃] : Mono φ where
  right_cancellation a b h := by
    ext
    · exact (cancel_mono φ.τ₁).1 congr(($h).τ₁)
    · exact (cancel_mono φ.τ₂).1 congr(($h).τ₂)
    · exact (cancel_mono φ.τ₃).1 congr(($h).τ₃)

/-- A split short complex `K.X₁ ⟶ K.X₂ ⟶ K.X₃` with `K.X₁` and `K.X₃` injective is an injective
object of the category of short complexes. For a monomorphism `f : X ⟶ Y` of short complexes
and `g : X ⟶ K`, the extension `Y ⟶ K` is built from an extension `b : Y.X₂ ⟶ K.X₁` of
`g.τ₂ ≫ s.r` and an extension `c : Y.X₃ ⟶ K.X₃` of `g.τ₃`. -/
theorem injective_shortComplex_of_splitting {K : ShortComplex C} (s : K.Splitting)
    [Injective K.X₁] [Injective K.X₃] : Injective K where
  factors {X Y} g f _ := by
    have : Mono f.τ₂ := inferInstanceAs (Mono (ShortComplex.π₂.map f))
    have : Mono f.τ₃ := inferInstanceAs (Mono (ShortComplex.π₃.map f))
    let b : Y.X₂ ⟶ K.X₁ := Injective.factorThru (g.τ₂ ≫ s.r) f.τ₂
    let c : Y.X₃ ⟶ K.X₃ := Injective.factorThru g.τ₃ f.τ₃
    have hb : f.τ₂ ≫ b = g.τ₂ ≫ s.r := Injective.comp_factorThru _ _
    have hc : f.τ₃ ≫ c = g.τ₃ := Injective.comp_factorThru _ _
    refine ⟨⟨Y.f ≫ b, b ≫ K.f + Y.g ≫ c ≫ s.s, c, by simp, by simp⟩, ?_⟩
    ext
    · simp only [ShortComplex.comp_τ₁]
      rw [f.comm₁₂_assoc, hb, ← g.comm₁₂_assoc, s.f_r, comp_id]
    · simp only [ShortComplex.comp_τ₂, Preadditive.comp_add]
      rw [reassoc_of% hb, f.comm₂₃_assoc, reassoc_of% hc, ← g.comm₂₃_assoc,
        ← Preadditive.comp_add, s.id, comp_id]
    · exact hc

/-- The first object of an injective object of the category of short complexes is injective:
a morphism `a : A ⟶ K.X₁` is a morphism of short complexes `(A ⟶ A ⟶ A) ⟶ K`, from the short
complex with the morphisms `𝟙 A` and `0`. -/
instance preservesInjectiveObjects_π₁ :
    (ShortComplex.π₁ : ShortComplex C ⥤ C).PreservesInjectiveObjects where
  injective_obj {K} _ := ⟨fun {A B} a m _ => by
    change A ⟶ K.X₁ at a
    let L (Z : C) : ShortComplex C := ShortComplex.mk (𝟙 Z) (0 : Z ⟶ Z) comp_zero
    let μ : L A ⟶ L B :=
      ⟨m, m, m, (comp_id m).trans (id_comp m).symm, comp_zero.trans zero_comp.symm⟩
    have : Mono μ := @shortComplex_mono_of_mono_τ _ _ _ _ _ μ ‹_› ‹_› ‹_›
    let α : L A ⟶ K := ⟨a, a ≫ K.f, 0, (id_comp _).symm, by simp [L]⟩
    exact ⟨(Injective.factorThru α μ).τ₁, congr(($(Injective.comp_factorThru α μ)).τ₁)⟩⟩

/-- The second object of an injective object of the category of short complexes is injective:
a morphism `a : A ⟶ K.X₂` is a morphism of short complexes `(A ⟶ A ⟶ A) ⟶ K`, from the short
complex with the morphisms `0` and `𝟙 A`. -/
instance preservesInjectiveObjects_π₂ :
    (ShortComplex.π₂ : ShortComplex C ⥤ C).PreservesInjectiveObjects where
  injective_obj {K} _ := ⟨fun {A B} a m _ => by
    change A ⟶ K.X₂ at a
    let L (Z : C) : ShortComplex C := ShortComplex.mk (0 : Z ⟶ Z) (𝟙 Z) zero_comp
    let μ : L A ⟶ L B :=
      ⟨m, m, m, comp_zero.trans zero_comp.symm, (comp_id m).trans (id_comp m).symm⟩
    have : Mono μ := @shortComplex_mono_of_mono_τ _ _ _ _ _ μ ‹_› ‹_› ‹_›
    let α : L A ⟶ K := ⟨0, a, a ≫ K.g, by simp [L], (id_comp _).symm⟩
    exact ⟨(Injective.factorThru α μ).τ₂, congr(($(Injective.comp_factorThru α μ)).τ₂)⟩⟩

/-- The third object of an injective object of the category of short complexes is injective:
a morphism `a : A ⟶ K.X₃` is a morphism of short complexes `(A ⟶ A ⟶ A) ⟶ K`, from the short
complex with the morphisms `0` and `0`. -/
instance preservesInjectiveObjects_π₃ :
    (ShortComplex.π₃ : ShortComplex C ⥤ C).PreservesInjectiveObjects where
  injective_obj {K} _ := ⟨fun {A B} a m _ => by
    change A ⟶ K.X₃ at a
    let L (Z : C) : ShortComplex C := ShortComplex.mk (0 : Z ⟶ Z) (0 : Z ⟶ Z) zero_comp
    let μ : L A ⟶ L B :=
      ⟨m, m, m, comp_zero.trans zero_comp.symm, comp_zero.trans zero_comp.symm⟩
    have : Mono μ := @shortComplex_mono_of_mono_τ _ _ _ _ _ μ ‹_› ‹_› ‹_›
    let α : L A ⟶ K := ⟨0, 0, a, by simp [L], by simp [L]⟩
    exact ⟨(Injective.factorThru α μ).τ₃, congr(($(Injective.comp_factorThru α μ)).τ₃)⟩⟩

/-- The cokernel of a monomorphism `φ : S ⟶ K` between short exact sequences is a short exact
sequence (a case of the 3×3 lemma). The snake lemma for `φ` gives the exact sequence
`Ker φ.τ₃ ⟶ Coker φ.τ₁ ⟶ Coker φ.τ₂ ⟶ Coker φ.τ₃`, in which `Ker φ.τ₃ = 0`. -/
theorem shortExact_cokernel {S K : ShortComplex C} (φ : S ⟶ K) [Mono φ] (hS : S.ShortExact)
    (hK : K.ShortExact) : (cokernel φ).ShortExact := by
  let snake : ShortComplex.SnakeInput C :=
    { L₀ := kernel φ
      L₁ := S
      L₂ := K
      L₃ := cokernel φ
      v₀₁ := kernel.ι φ
      v₁₂ := φ
      v₂₃ := cokernel.π φ
      w₀₂ := kernel.condition φ
      w₁₃ := cokernel.condition φ
      h₀ := kernelIsKernel φ
      h₃ := cokernelIsCokernel φ
      L₁_exact := hS.exact
      epi_L₁_g := hS.epi_g
      L₂_exact := hK.exact
      mono_L₂_f := hK.mono_f }
  have : Epi K.g := hK.epi_g
  have h₀ : IsZero (kernel φ).X₃ := ShortComplex.π₃.map_isZero (isZero_kernel_of_mono φ)
  exact
    { exact := snake.L₃_exact
      mono_f := (ShortComplex.exact_iff_mono _ (h₀.eq_of_src _ _)).1 snake.L₂'_exact
      epi_g := snake.epi_L₃_g }

namespace Horseshoe

variable [EnoughInjectives C]

/-- The split short exact sequence `I ⟶ I ⊞ J ⟶ J` of injective objects into which the short
complex `S` maps: `I` is the chosen injective object that contains `S.X₂` and `J` is the one that
contains `S.X₃`. -/
noncomputable def under (S : ShortComplex C) : ShortComplex C :=
  ShortComplex.mk
    (biprod.inl : Injective.under S.X₂ ⟶ Injective.under S.X₂ ⊞ Injective.under S.X₃)
    biprod.snd biprod.inl_snd

/-- The splitting of `Horseshoe.under S`, the short complex `I ⟶ I ⊞ J ⟶ J`. -/
noncomputable def underSplitting (S : ShortComplex C) : (under S).Splitting :=
  ShortComplex.Splitting.ofHasBinaryBiproduct _ _

/-- The split short exact sequence `Horseshoe.under S` is an injective object of the category
of short complexes. -/
instance injective_under (S : ShortComplex C) : Injective (under S) :=
  have : Injective (under S).X₁ := inferInstanceAs (Injective (Injective.under S.X₂))
  have : Injective (under S).X₃ := inferInstanceAs (Injective (Injective.under S.X₃))
  injective_shortComplex_of_splitting (underSplitting S)

/-- The morphism from a short complex `S` to the split short exact sequence
`Horseshoe.under S = (I ⟶ I ⊞ J ⟶ J)`. Its components are `S.f ≫ i`, the pair `(i, S.g ≫ j)`
and `j`, where `i : S.X₂ ⟶ I` and `j : S.X₃ ⟶ J` are the chosen monomorphisms. -/
noncomputable def ι (S : ShortComplex C) : S ⟶ under S where
  τ₁ := S.f ≫ Injective.ι S.X₂
  τ₂ := biprod.lift (Injective.ι S.X₂) (S.g ≫ Injective.ι S.X₃)
  τ₃ := Injective.ι S.X₃
  comm₁₂ := by
    dsimp [under]
    ext <;> simp
  comm₂₃ := by simp [under]

/-- The morphism `Horseshoe.ι S` is a monomorphism when `S.f` is one. -/
instance mono_ι (S : ShortComplex C) [Mono S.f] : Mono (ι S) :=
  have : Mono (ι S).τ₁ := inferInstanceAs (Mono (S.f ≫ Injective.ι S.X₂))
  have : Mono (ι S).τ₂ :=
    mono_of_mono_fac (biprod.lift_fst (Injective.ι S.X₂) (S.g ≫ Injective.ι S.X₃))
  have : Mono (ι S).τ₃ := inferInstanceAs (Mono (Injective.ι S.X₃))
  shortComplex_mono_of_mono_τ (ι S)

/-- The syzygies of a short complex `S`: `syzygy S 0 = S`, and `syzygy S (n + 1)` is the cokernel
of `Horseshoe.ι (syzygy S n)`. -/
noncomputable def syzygy (S : ShortComplex C) : ℕ → ShortComplex C
  | 0 => S
  | n + 1 => cokernel (ι (syzygy S n))

/-- The syzygies of a short exact sequence are short exact sequences. -/
theorem shortExact_syzygy {S : ShortComplex C} (hS : S.ShortExact) (n : ℕ) :
    (syzygy S n).ShortExact := by
  induction n with
  | zero => exact hS
  | succ n ih =>
    have := ih.mono_f
    exact shortExact_cokernel _ ih (underSplitting _).shortExact

/-- The projection from `Horseshoe.under (syzygy S n)` to the next syzygy, its cokernel. -/
noncomputable def syzygyπ (S : ShortComplex C) (n : ℕ) :
    under (syzygy S n) ⟶ syzygy S (n + 1) :=
  cokernel.π (ι (syzygy S n))

/-- The projection `Horseshoe.syzygyπ S n` is an epimorphism. -/
instance epi_syzygyπ (S : ShortComplex C) (n : ℕ) : Epi (syzygyπ S n) :=
  inferInstanceAs (Epi (cokernel.π (ι (syzygy S n))))

/-- The composite `syzygy S n ⟶ under (syzygy S n) ⟶ syzygy S (n + 1)` is zero. -/
@[reassoc (attr := simp)]
theorem ι_syzygyπ (S : ShortComplex C) (n : ℕ) : ι (syzygy S n) ≫ syzygyπ S n = 0 :=
  cokernel.condition _

/-- The cochain complex of short complexes `under (syzygy S 0) ⟶ under (syzygy S 1) ⟶ ⋯`.
Each term is a split short exact sequence of injective objects, and the differential is
`under (syzygy S n) ⟶ syzygy S (n + 1) ⟶ under (syzygy S (n + 1))`. -/
noncomputable def cocomplex (S : ShortComplex C) : CochainComplex (ShortComplex C) ℕ :=
  CochainComplex.of (fun n => under (syzygy S n)) (fun n => syzygyπ S n ≫ ι (syzygy S (n + 1)))
    (fun n => by simp)

/-- The term of degree `n` of `Horseshoe.cocomplex S`. -/
@[simp]
theorem cocomplex_X (S : ShortComplex C) (n : ℕ) : (cocomplex S).X n = under (syzygy S n) :=
  rfl

/-- The differential of `Horseshoe.cocomplex S`. -/
@[simp]
theorem cocomplex_d (S : ShortComplex C) (n : ℕ) :
    (cocomplex S).d n (n + 1) = syzygyπ S n ≫ ι (syzygy S (n + 1)) :=
  CochainComplex.of_d (fun n => under (syzygy S n))
    (fun n => syzygyπ S n ≫ ι (syzygy S (n + 1))) n

/-- The composite `S ⟶ under S ⟶ under (syzygy S 1)` is zero. -/
@[simp]
theorem ι_cocomplex_d (S : ShortComplex C) : ι S ≫ (cocomplex S).d 0 1 = 0 := by
  rw [cocomplex_d]
  have h := ι_syzygyπ_assoc S 0 (ι (syzygy S 1))
  rw [zero_comp] at h
  exact h

/-- Each term of `Horseshoe.cocomplex S` is a short exact sequence. -/
theorem shortExact_cocomplex_X (S : ShortComplex C) (n : ℕ) : ((cocomplex S).X n).ShortExact :=
  (underSplitting (syzygy S n)).shortExact

/-- The complex `Horseshoe.cocomplex S` is exact in the degrees `n + 1` when `S` is short
exact. -/
theorem exact_cocomplex {S : ShortComplex C} (hS : S.ShortExact) (n : ℕ) :
    (ShortComplex.mk ((cocomplex S).d n (n + 1)) ((cocomplex S).d (n + 1) (n + 2))
      ((cocomplex S).d_comp_d _ _ _)).Exact := by
  have := (shortExact_syzygy hS (n + 1)).mono_f
  have := (shortExact_syzygy hS (n + 2)).mono_f
  let T : ShortComplex (ShortComplex C) :=
    ShortComplex.mk (ι (syzygy S (n + 1))) (syzygyπ S (n + 1)) (ι_syzygyπ S (n + 1))
  have hT : T.Exact := ShortComplex.exact_of_g_is_cokernel _ (cokernelIsCokernel _)
  let T' : ShortComplex (ShortComplex C) :=
    ShortComplex.mk (syzygyπ S n ≫ ι (syzygy S (n + 1))) (syzygyπ S (n + 1)) (by simp)
  let T'' : ShortComplex (ShortComplex C) :=
    ShortComplex.mk (syzygyπ S n ≫ ι (syzygy S (n + 1)))
      (syzygyπ S (n + 1) ≫ ι (syzygy S (n + 2))) (by simp)
  let a : T' ⟶ T :=
    { τ₁ := syzygyπ S n
      τ₂ := 𝟙 _
      τ₃ := 𝟙 _
      comm₁₂ := by simp [T, T']
      comm₂₃ := by simp [T, T'] }
  let b : T' ⟶ T'' :=
    { τ₁ := 𝟙 _
      τ₂ := 𝟙 _
      τ₃ := ι (syzygy S (n + 2))
      comm₁₂ := by simp [T', T'']
      comm₂₃ := by simp [T', T''] }
  have : Epi a.τ₁ := inferInstanceAs (Epi (syzygyπ S n))
  have : IsIso a.τ₂ := inferInstanceAs (IsIso (𝟙 _))
  have : Mono a.τ₃ := inferInstanceAs (Mono (𝟙 _))
  have : Epi b.τ₁ := inferInstanceAs (Epi (𝟙 _))
  have : IsIso b.τ₂ := inferInstanceAs (IsIso (𝟙 _))
  have : Mono b.τ₃ := inferInstanceAs (Mono (ι (syzygy S (n + 2))))
  have hT'' : T''.Exact := (ShortComplex.exact_iff_of_epi_of_isIso_of_mono b).1
    ((ShortComplex.exact_iff_of_epi_of_isIso_of_mono a).2 hT)
  simp only [cocomplex_d]
  exact hT''

/-- The sequence `S ⟶ under S ⟶ under (syzygy S 1)` is exact when `S` is short exact. -/
theorem exact₀_cocomplex {S : ShortComplex C} (hS : S.ShortExact) :
    (ShortComplex.mk (ι S) ((cocomplex S).d 0 1) (ι_cocomplex_d S)).Exact := by
  have := (shortExact_syzygy hS 1).mono_f
  let T : ShortComplex (ShortComplex C) :=
    ShortComplex.mk (ι (syzygy S 0)) (syzygyπ S 0) (ι_syzygyπ S 0)
  have hT : T.Exact := ShortComplex.exact_of_g_is_cokernel _ (cokernelIsCokernel _)
  let T'' : ShortComplex (ShortComplex C) :=
    ShortComplex.mk (ι (syzygy S 0)) (syzygyπ S 0 ≫ ι (syzygy S 1)) (by simp)
  let b : T ⟶ T'' :=
    { τ₁ := 𝟙 _
      τ₂ := 𝟙 _
      τ₃ := ι (syzygy S 1)
      comm₁₂ := by simp [T, T'']
      comm₂₃ := by simp [T, T''] }
  have : Epi b.τ₁ := inferInstanceAs (Epi (𝟙 _))
  have : IsIso b.τ₂ := inferInstanceAs (IsIso (𝟙 _))
  have : Mono b.τ₃ := inferInstanceAs (Mono (ι (syzygy S 1)))
  have hT'' : T''.Exact := (ShortComplex.exact_iff_of_epi_of_isIso_of_mono b).1 hT
  simp only [cocomplex_d]
  exact hT''

/-- The augmentation of `Horseshoe.cocomplex S`: the morphism of cochain complexes from `S`, in
degree 0, that is `Horseshoe.ι S` in degree 0. -/
noncomputable def resolutionι (S : ShortComplex C) :
    (CochainComplex.single₀ (ShortComplex C)).obj S ⟶ cocomplex S :=
  (CochainComplex.fromSingle₀Equiv _ _).symm ⟨ι S, ι_cocomplex_d S⟩

/-- The component of degree 0 of the augmentation of `Horseshoe.cocomplex S`. -/
@[simp]
theorem resolutionι_f_zero (S : ShortComplex C) : (resolutionι S).f 0 = ι S :=
  CochainComplex.fromSingle₀Equiv_symm_apply_f_zero _ _

/-- The horseshoe lemma (Tôhoku §2.3, p. 24, with Cartan–Eilenberg, Chapter V): a short exact
sequence `S` in an abelian category with enough injectives has an injective resolution in the
category of short complexes whose terms are split short exact sequences of injective objects
(`Horseshoe.shortExact_cocomplex_X`). The three complexes of its terms are injective
resolutions of `S.X₁`, `S.X₂` and `S.X₃`, and they form a short exact sequence of complexes. -/
noncomputable def resolution {S : ShortComplex C} (hS : S.ShortExact) :
    InjectiveResolution S where
  cocomplex := cocomplex S
  injective n := inferInstanceAs (Injective (under (syzygy S n)))
  ι := resolutionι S
  quasiIso := ⟨fun n => by
    cases n with
    | zero =>
      have := hS.mono_f
      rw [CochainComplex.quasiIsoAt₀_iff, ShortComplex.quasiIso_iff_of_zeros]
      · refine (ShortComplex.exact_and_mono_f_iff_of_iso ?_).2
          ⟨exact₀_cocomplex hS, inferInstanceAs (Mono (ι S))⟩
        exact ShortComplex.isoMk (Iso.refl _) (Iso.refl _) (Iso.refl _)
          ((id_comp _).trans ((resolutionι_f_zero S).symm.trans (comp_id _).symm))
          ((id_comp _).trans (comp_id _).symm)
      all_goals rfl
    | succ n =>
      rw [quasiIsoAt_iff_exactAt]
      · rw [HomologicalComplex.exactAt_iff' _ n (n + 1) (n + 1 + 1) (by simp) (by simp)]
        exact exact_cocomplex hS n
      · apply CochainComplex.exactAt_succ_single_obj⟩

/-- The terms of the horseshoe resolution of a short exact sequence are short exact
sequences. -/
theorem shortExact_resolution_cocomplex_X {S : ShortComplex C} (hS : S.ShortExact) (n : ℕ) :
    ((resolution hS).cocomplex.X n).ShortExact :=
  shortExact_cocomplex_X S n

end Horseshoe

end ProjectEpisteme
