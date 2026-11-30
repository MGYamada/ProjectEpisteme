/-
Copyright (c) 2026 Masahiko G. Yamada. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.CStarAlgebra.GelfandDuality
public import Mathlib.RingTheory.Spectrum.Maximal.Topology
public import Mathlib.Topology.Category.CompHaus.Basic

/-!
# alg-d, Chapter 0: 自然変換・圏同値, 例 3 (Gelfand–Naimark as an equivalence of categories)

Source: alg-d, 「全ての概念はKan拡張である」, Chapter 0, `equivalence.pdf`
(<https://alg-d.com/math/kan_extension/equivalence.pdf>), printed date 2026-08-08,
SHA-256 `9a3449da461c857326afe97fa9bfcfbb41c5febad1a4a552daf99730347bf934`,
retrieved 2026-11-26, 例 3 and the prose before it (pp.4–5).
Ledger: `docs/ledger/algd/C0-EQUIV.md`.

The source takes the functor `F : CptHaus^op → C*-Alg` with `F(X)` the continuous complex-valued
functions on `X` and `F f (g) = g ∘ f`, and the functor `G : C*-Alg → CptHaus^op` with `G(A)` the
set of maximal ideals of `A` in the Zariski topology. It states `G(F(X)) ≅ X` and
`F(G(A)) ≅ A`, and quotes the equivalence `CptHaus^op ≃ C*-Alg` (Gelfand–Naimark) without proof.

This module is separate from `ProjectEpisteme.Category.AlgD.C0.Equivalence` so that the
categorical module does not import functional analysis. It imports only mathlib.

## Conventions

* The source composes as `g ∘ f` and writes `GF` for `F` followed by `G`; mathlib writes `f ≫ g`
  and `F ⋙ G`. So the source's `GF ≅ id` is `F ⋙ G ≅ 𝟭 _`.
* `CptHaus` is mathlib's `CompHaus.{u}`. The opposite sits on `CompHaus`, as in the source.
* `C*-Alg` is `CommCStarAlgCat.{u}`, defined here because the pinned mathlib has no such
  category. Its objects are the types in `Type u` with mathlib's class `CommCStarAlgebra` (unital
  commutative complex C*-algebras). Its morphisms are the star-algebra homomorphisms
  `A →⋆ₐ[ℂ] B`, which preserve the unit; the source's `F f` does.
* `F` is `functionAlgebra`. The source's `G` is `maximalSpectrumFunctor`: mathlib's
  `MaximalSpectrum A` carries the Zariski topology, whose closed sets are the hulls
  `{m | I ≤ m}` of the ideals `I` (`maximalSpectrum_isClosed_iff`, `maximalSpectrum_closure_eq`).
* mathlib's Gelfand duality uses the characters of `A` with the weak-* topology instead,
  here `characterSpaceFunctor`. The equivalence `gelfandDuality` is assembled from mathlib's
  `gelfandStarTransform` and `WeakDual.CharacterSpace.homeoEval`. Sending a character to its
  kernel is a homeomorphism onto the maximal spectrum (`kerHomeo`), natural in `A`
  (`maximalSpectrumIso`), and this gives the equivalence `gelfandDualityMaximal` with the
  source's `G`.
* "`C ≃ D`" is stated as `Nonempty (C ≌ D)` together with the two natural isomorphisms of the
  source's definition, as in ALGD-C0-EQUIV-D03.
* The source remarks that `F` and `G` do not give an isomorphism of categories, because
  `G(F(X)) ≅ X` and `F(G(A)) ≅ A` are not equalities. This is not a theorem here: an equality
  of objects is an equality of types, and Lean does not decide whether two types in bijection,
  such as `MaximalSpectrum C(X, ℂ)` and `X`, are equal. The comparison maps are the evaluation
  homeomorphism and the Gelfand transform (`gelfandDuality_unitIso_inv_app`,
  `gelfandDuality_counitIso_inv_app`).
* All definitions that involve `ℂ` are noncomputable, and the results use choice through
  mathlib's Gelfand theory.
-/

@[expose] public section

namespace ProjectEpisteme.AlgD.CatEquivalence.Gelfand

open CategoryTheory Opposite WeakDual

universe u

/-! ## The category of unital commutative C*-algebras -/

/-- The category `C*-Alg` of the source: unital commutative complex C*-algebras, with carrier in
`Type u`, and unital star-algebra homomorphisms. -/
structure CommCStarAlgCat : Type (u + 1) where
  /-- The object of `C*-Alg` on a type with a `CommCStarAlgebra` structure. -/
  of ::
  /-- The underlying type. -/
  carrier : Type u
  [commCStarAlgebra : CommCStarAlgebra carrier]

namespace CommCStarAlgCat

attribute [instance] commCStarAlgebra

instance : CoeSort CommCStarAlgCat.{u} (Type u) := ⟨carrier⟩

/-- A morphism of `C*-Alg`: a unital star-algebra homomorphism. -/
@[ext]
structure Hom (A B : CommCStarAlgCat.{u}) where
  /-- The underlying unital star-algebra homomorphism. -/
  hom : A →⋆ₐ[ℂ] B

instance : Category CommCStarAlgCat.{u} where
  Hom A B := Hom A B
  id A := ⟨StarAlgHom.id ℂ A⟩
  comp f g := ⟨g.hom.comp f.hom⟩

@[simp]
lemma hom_id (A : CommCStarAlgCat.{u}) : (𝟙 A : A ⟶ A).hom = StarAlgHom.id ℂ A := rfl

@[simp]
lemma hom_comp {A B C : CommCStarAlgCat.{u}} (f : A ⟶ B) (g : B ⟶ C) :
    (f ≫ g).hom = g.hom.comp f.hom := rfl

@[ext]
lemma hom_ext {A B : CommCStarAlgCat.{u}} {f g : A ⟶ B} (h : f.hom = g.hom) : f = g :=
  Hom.ext h

/-- A star-algebra isomorphism is an isomorphism of `C*-Alg`. -/
noncomputable def isoOfStarAlgEquiv {A B : CommCStarAlgCat.{u}} (e : A ≃⋆ₐ[ℂ] B) : A ≅ B where
  hom := ⟨e.toStarAlgHom⟩
  inv := ⟨e.symm.toStarAlgHom⟩
  hom_inv_id := by ext a; exact e.symm_apply_apply a
  inv_hom_id := by ext b; exact e.apply_symm_apply b

end CommCStarAlgCat

/-! ## The functors `F` and `G` -/

/-- The source's `F : CptHaus^op → C*-Alg`: a compact Hausdorff space `X` goes to the algebra
`C(X, ℂ)` of continuous complex-valued functions, and a continuous map `f : X → Y` goes to
`g ↦ g ∘ f`. -/
noncomputable def functionAlgebra : CompHaus.{u}ᵒᵖ ⥤ CommCStarAlgCat.{u} where
  obj X := .of C(X.unop, ℂ)
  map f := ⟨ContinuousMap.compStarAlgHom' ℂ ℂ f.unop.hom.hom⟩

@[simp]
lemma functionAlgebra_obj (X : CompHaus.{u}ᵒᵖ) :
    functionAlgebra.obj X = .of C(X.unop, ℂ) := rfl

/-- `F f (g) = g ∘ f`. -/
@[simp]
lemma functionAlgebra_map_apply {X Y : CompHaus.{u}} (f : X ⟶ Y) (g : C(Y, ℂ)) :
    (functionAlgebra.map f.op).hom g = g.comp f.hom.hom := rfl

/-- The character-space form of `G : C*-Alg → CptHaus^op`: an algebra `A` goes to its characters
with the weak-* topology, and `φ : A → B` goes to precomposition with `φ`. -/
noncomputable def characterSpaceFunctor : CommCStarAlgCat.{u} ⥤ CompHaus.{u}ᵒᵖ where
  obj A := op (CompHaus.of (characterSpace ℂ A))
  map φ := (CompHausLike.ofHom _ (CharacterSpace.compContinuousMap φ.hom)).op

@[simp]
lemma characterSpaceFunctor_obj (A : CommCStarAlgCat.{u}) :
    characterSpaceFunctor.obj A = op (CompHaus.of (characterSpace ℂ A)) := rfl

/-- `characterSpaceFunctor` sends `φ` to mathlib's `WeakDual.CharacterSpace.compContinuousMap`,
the map `χ ↦ χ ∘ φ` of characters (`compContinuousMap_apply_apply`). -/
@[simp]
lemma characterSpaceFunctor_map {A B : CommCStarAlgCat.{u}} (φ : A ⟶ B) :
    characterSpaceFunctor.map φ =
      (CompHausLike.ofHom _ (CharacterSpace.compContinuousMap φ.hom)).op := rfl

/-- Precomposition of characters, pointwise: `(χ ∘ ψ)(a) = χ(ψ(a))`. -/
lemma compContinuousMap_apply_apply {A B : Type u} [CommCStarAlgebra A] [CommCStarAlgebra B]
    (ψ : A →⋆ₐ[ℂ] B) (χ : characterSpace ℂ B) (a : A) :
    CharacterSpace.compContinuousMap ψ χ a = χ (ψ a) := rfl

/-! ## The equivalence -/

/-- The Gelfand transform of a continuous function `g` on a compact Hausdorff space `X` is `g`
transported along the homeomorphism `X ≃ₜ characterSpace ℂ C(X, ℂ)`: a character of `C(X, ℂ)` is
the evaluation at a point `x`, and it sends `g` to `g x`. -/
lemma gelfandStarTransform_continuousMap (X : Type u) [TopologicalSpace X] [CompactSpace X]
    [T2Space X] (g : C(X, ℂ)) :
    gelfandStarTransform C(X, ℂ) g = g.comp ((CharacterSpace.homeoEval X ℂ).symm : C(_, _)) := by
  ext φ
  obtain ⟨x, rfl⟩ := (CharacterSpace.homeoEval X ℂ).surjective φ
  change CharacterSpace.homeoEval X ℂ x g =
    g ((CharacterSpace.homeoEval X ℂ).symm (CharacterSpace.homeoEval X ℂ x))
  rw [Homeomorph.symm_apply_apply]
  rfl

/-- Gelfand duality as an equivalence of categories `CptHaus^op ≌ C*-Alg`. Its functor is `F`
and its inverse is the character space. The unit is the inverse of the evaluation homeomorphism
`X ≃ₜ characterSpace ℂ C(X, ℂ)`, and the counit is the inverse of the Gelfand transform
`A ≃⋆ₐ[ℂ] C(characterSpace ℂ A, ℂ)`. Naturality is mathlib's `homeoEval_naturality` and
`gelfandStarTransform_naturality`, and the triangle identity is
`gelfandStarTransform_continuousMap`. -/
noncomputable def gelfandDuality : CompHaus.{u}ᵒᵖ ≌ CommCStarAlgCat.{u} where
  functor := functionAlgebra
  inverse := characterSpaceFunctor
  unitIso := (NatIso.ofComponents
    (fun X : CompHaus.{u}ᵒᵖ ↦
      (CompHausLike.isoOfHomeo (CharacterSpace.homeoEval X.unop ℂ)).op) (by
      intro X Y f
      apply Quiver.Hom.unop_inj
      ext x
      exact DFunLike.congr_fun
        (CharacterSpace.homeoEval_naturality (𝕜 := ℂ) f.unop.hom.hom).symm x)).symm
  counitIso := (NatIso.ofComponents
    (fun A : CommCStarAlgCat.{u} ↦
      CommCStarAlgCat.isoOfStarAlgEquiv (gelfandStarTransform A)) (by
      intro A B φ
      exact CommCStarAlgCat.hom_ext (gelfandStarTransform_naturality φ.hom))).symm
  functor_unitIso_comp X := by
    ext g
    exact (StarAlgEquiv.symm_apply_eq (gelfandStarTransform C(X.unop, ℂ))).2
      (gelfandStarTransform_continuousMap X.unop g).symm

@[simp]
lemma gelfandDuality_functor : gelfandDuality.{u}.functor = functionAlgebra := rfl

@[simp]
lemma gelfandDuality_inverse : gelfandDuality.{u}.inverse = characterSpaceFunctor := rfl

/-- The inverse of the unit of `gelfandDuality` at `X` is the evaluation homeomorphism
`x ↦ (g ↦ g x)` from `X` onto the characters of `C(X, ℂ)`. -/
lemma gelfandDuality_unitIso_inv_app (X : CompHaus.{u}ᵒᵖ) :
    gelfandDuality.unitIso.inv.app X =
      (CompHausLike.isoOfHomeo (CharacterSpace.homeoEval X.unop ℂ)).hom.op := rfl

/-- The inverse of the counit of `gelfandDuality` at `A` is the Gelfand transform
`a ↦ (χ ↦ χ a)`. -/
lemma gelfandDuality_counitIso_inv_app (A : CommCStarAlgCat.{u}) :
    (gelfandDuality.counitIso.inv.app A).hom = (gelfandStarTransform A).toStarAlgHom := rfl

/-! ## Maximal ideals and the hull–kernel topology -/

/-- The Zariski topology on the maximal spectrum of a commutative ring is the hull–kernel
topology: the closed sets are the hulls `{m | I ≤ m}` of the ideals `I`. -/
theorem maximalSpectrum_isClosed_iff {R : Type u} [CommRing R] (S : Set (MaximalSpectrum R)) :
    IsClosed S ↔ ∃ I : Ideal R, S = {m | I ≤ m.asIdeal} := by
  rw [isClosed_induced_iff]
  constructor
  · rintro ⟨t, ht, rfl⟩
    obtain ⟨I, rfl⟩ := (PrimeSpectrum.isClosed_iff_zeroLocus_ideal t).1 ht
    exact ⟨I, rfl⟩
  · rintro ⟨I, rfl⟩
    exact ⟨PrimeSpectrum.zeroLocus I, PrimeSpectrum.isClosed_zeroLocus _, rfl⟩

/-- In the Zariski topology on the maximal spectrum, the closure of a set `S` is the hull of its
kernel `⨅ n ∈ S, n`. -/
theorem maximalSpectrum_closure_eq {R : Type u} [CommRing R] (S : Set (MaximalSpectrum R)) :
    closure S = {m | ⨅ n ∈ S, n.asIdeal ≤ m.asIdeal} := by
  apply Set.Subset.antisymm
  · refine closure_minimal (fun n hn ↦ ?_) ((maximalSpectrum_isClosed_iff _).2 ⟨_, rfl⟩)
    exact iInf₂_le (f := fun (n : MaximalSpectrum R) (_ : n ∈ S) ↦ n.asIdeal) n hn
  · obtain ⟨I, hI⟩ := (maximalSpectrum_isClosed_iff (closure S)).1 isClosed_closure
    intro m hm
    rw [hI]
    have hle : I ≤ ⨅ n ∈ S, n.asIdeal :=
      le_iInf₂ fun n hn ↦ (hI ▸ subset_closure hn : n ∈ {m | I ≤ m.asIdeal})
    exact hle.trans hm

section Kernel

variable (A : Type u) [CommCStarAlgebra A]

/-- The kernel of a character, as a point of the maximal spectrum. -/
noncomputable def kerMaximal (φ : characterSpace ℂ A) : MaximalSpectrum A :=
  ⟨RingHom.ker φ, inferInstance⟩

/-- Every maximal ideal of a unital commutative C*-algebra is the kernel of exactly one
character. -/
lemma kerMaximal_bijective : Function.Bijective (kerMaximal A) := by
  constructor
  · intro φ ψ h
    exact CharacterSpace.ext_ker congr(($h).asIdeal)
  · intro m
    refine ⟨m.asIdeal.toCharacterSpace, MaximalSpectrum.ext ?_⟩
    exact (m.isMaximal.eq_of_le (ker_isMaximal m.asIdeal.toCharacterSpace).ne_top fun a ha ↦
      m.asIdeal.toCharacterSpace_apply_eq_zero_of_mem ha).symm

/-- The kernel map is continuous from the weak-* topology to the Zariski topology: the preimage
of the hull of `I` is the set of characters vanishing on `I`. -/
lemma kerMaximal_continuous : Continuous (kerMaximal A) := by
  rw [continuous_iff_isClosed]
  intro S hS
  obtain ⟨I, rfl⟩ := (maximalSpectrum_isClosed_iff S).1 hS
  have : kerMaximal A ⁻¹' {m | I ≤ m.asIdeal} = ⋂ a ∈ I, {φ : characterSpace ℂ A | φ a = 0} := by
    ext φ
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_iInter]
    rfl
  rw [this]
  exact isClosed_biInter fun a _ ↦
    isClosed_eq (map_continuous (gelfandTransform ℂ A a)) continuous_const

/-- The kernel map is closed. A weak-* closed set `K` of characters goes to the hull of
`⨅ φ ∈ K, ker φ`: for a character `ψ ∉ K`, Urysohn's lemma and the surjectivity of the Gelfand
transform give an element of `A` on which every character in `K` vanishes and `ψ` does not. -/
lemma kerMaximal_isClosedMap : IsClosedMap (kerMaximal A) := by
  intro K hK
  rw [maximalSpectrum_isClosed_iff]
  refine ⟨⨅ φ ∈ K, RingHom.ker φ, Set.Subset.antisymm ?_ ?_⟩
  · rintro _ ⟨φ, hφ, rfl⟩
    exact iInf₂_le (f := fun (φ : characterSpace ℂ A) (_ : φ ∈ K) ↦ RingHom.ker φ) φ hφ
  · intro m hm
    obtain ⟨ψ, rfl⟩ := (kerMaximal_bijective A).2 m
    refine ⟨ψ, ?_, rfl⟩
    by_contra hψ
    obtain ⟨f, hf₀, hf₁, -⟩ := exists_continuous_zero_one_of_isClosed hK
      (isClosed_singleton (x := ψ)) (Set.disjoint_singleton_right.2 hψ)
    obtain ⟨a, ha⟩ := (gelfandTransform_bijective A).2
      ((⟨fun x : ℝ ↦ (x : ℂ), Complex.continuous_ofReal⟩ : C(ℝ, ℂ)).comp f)
    have hval (φ : characterSpace ℂ A) : φ a = (f φ : ℂ) := congr($ha φ)
    have hmem : a ∈ ⨅ φ ∈ K, RingHom.ker φ := by
      simp only [Ideal.mem_iInf, RingHom.mem_ker]
      intro φ hφ
      rw [hval, hf₀ hφ]
      simp
    have h0 : ψ a = 0 := hm hmem
    rw [hval, hf₁ rfl] at h0
    simp at h0

/-- For a unital commutative C*-algebra `A`, sending a character to its kernel is a homeomorphism
from the character space with the weak-* topology onto the maximal ideals with the Zariski
(hull–kernel) topology. -/
noncomputable def kerHomeo : characterSpace ℂ A ≃ₜ MaximalSpectrum A :=
  (Equiv.ofBijective (kerMaximal A) (kerMaximal_bijective A)).toHomeomorphOfContinuousClosed
    (kerMaximal_continuous A) (kerMaximal_isClosedMap A)

@[simp]
lemma kerHomeo_apply_asIdeal (φ : characterSpace ℂ A) :
    (kerHomeo A φ).asIdeal = RingHom.ker φ := rfl

/-- The weak-* topology on the character space is the hull–kernel topology: a set of characters
is closed exactly when it consists of the characters vanishing on some ideal. -/
theorem characterSpace_isClosed_iff (S : Set (characterSpace ℂ A)) :
    IsClosed S ↔ ∃ I : Ideal A, S = {φ | I ≤ RingHom.ker φ} := by
  constructor
  · intro hS
    obtain ⟨I, hI⟩ := (maximalSpectrum_isClosed_iff _).1 (kerMaximal_isClosedMap A S hS)
    refine ⟨I, ?_⟩
    rw [← Set.preimage_image_eq S (kerMaximal_bijective A).1, hI]
    rfl
  · rintro ⟨I, rfl⟩
    exact ((maximalSpectrum_isClosed_iff _).2 ⟨I, rfl⟩).preimage (kerMaximal_continuous A)

/-- The maximal ideals of a unital commutative C*-algebra form a compact space. -/
instance maximalSpectrum_compactSpace : CompactSpace (MaximalSpectrum A) :=
  (kerHomeo A).compactSpace

/-- The maximal ideals of a unital commutative C*-algebra form a Hausdorff space. -/
instance maximalSpectrum_t2Space : T2Space (MaximalSpectrum A) :=
  (kerHomeo A).t2Space

end Kernel

section Comap

variable {A B : Type u} [CommCStarAlgebra A] [CommCStarAlgebra B]

/-- The preimage of the kernel of a character `χ` under `ψ` is the kernel of `χ ∘ ψ`. -/
lemma comap_ker (ψ : A →⋆ₐ[ℂ] B) (χ : characterSpace ℂ B) :
    (RingHom.ker χ).comap ψ = RingHom.ker (CharacterSpace.compContinuousMap ψ χ) := rfl

/-- The preimage of a maximal ideal under a unital star-algebra homomorphism of unital commutative
C*-algebras is maximal, and taking preimages is continuous for the Zariski topologies. -/
noncomputable def comapMaximal (ψ : A →⋆ₐ[ℂ] B) : C(MaximalSpectrum B, MaximalSpectrum A) where
  toFun m := ⟨m.asIdeal.comap ψ, by
    obtain ⟨χ, rfl⟩ := (kerMaximal_bijective B).2 m
    exact (kerMaximal A (CharacterSpace.compContinuousMap ψ χ)).isMaximal⟩
  continuous_toFun := by
    rw [continuous_iff_isClosed]
    intro S hS
    obtain ⟨I, rfl⟩ := (maximalSpectrum_isClosed_iff S).1 hS
    refine (maximalSpectrum_isClosed_iff _).2 ⟨I.map ψ, ?_⟩
    ext m
    exact Ideal.map_le_iff_le_comap.symm

@[simp]
lemma comapMaximal_asIdeal (ψ : A →⋆ₐ[ℂ] B) (m : MaximalSpectrum B) :
    (comapMaximal ψ m).asIdeal = m.asIdeal.comap ψ := rfl

end Comap

/-- The source's `G : C*-Alg → CptHaus^op`: an algebra `A` goes to the set of its maximal ideals
with the Zariski topology, and `φ : A → B` goes to the preimage map `m ↦ φ⁻¹(m)`. -/
noncomputable def maximalSpectrumFunctor : CommCStarAlgCat.{u} ⥤ CompHaus.{u}ᵒᵖ where
  obj A := op (CompHaus.of (MaximalSpectrum A))
  map φ := (CompHausLike.ofHom _ (comapMaximal φ.hom)).op

@[simp]
lemma maximalSpectrumFunctor_obj (A : CommCStarAlgCat.{u}) :
    maximalSpectrumFunctor.obj A = op (CompHaus.of (MaximalSpectrum A)) := rfl

/-- `maximalSpectrumFunctor` sends `φ` to the preimage map `m ↦ φ⁻¹(m)` of maximal ideals
(`comapMaximal_asIdeal`). -/
@[simp]
lemma maximalSpectrumFunctor_map {A B : CommCStarAlgCat.{u}} (φ : A ⟶ B) :
    maximalSpectrumFunctor.map φ = (CompHausLike.ofHom _ (comapMaximal φ.hom)).op := rfl

/-- The kernel homeomorphisms `kerHomeo` form a natural isomorphism between the maximal-ideal
form and the character-space form of `G`. -/
noncomputable def maximalSpectrumIso :
    maximalSpectrumFunctor.{u} ≅ characterSpaceFunctor.{u} :=
  NatIso.ofComponents
    (fun A : CommCStarAlgCat.{u} ↦ (CompHausLike.isoOfHomeo (kerHomeo A)).op) (by
      intro A B φ
      apply Quiver.Hom.unop_inj
      ext χ
      exact MaximalSpectrum.ext (comap_ker φ.hom χ).symm)

/-- Gelfand duality `CptHaus^op ≌ C*-Alg` with the source's functors: its functor is `F` and its
inverse is `G`, the maximal ideals with the Zariski topology. -/
noncomputable def gelfandDualityMaximal : CompHaus.{u}ᵒᵖ ≌ CommCStarAlgCat.{u} :=
  gelfandDuality.changeInverse maximalSpectrumIso.symm

@[simp]
lemma gelfandDualityMaximal_functor :
    gelfandDualityMaximal.{u}.functor = functionAlgebra := rfl

@[simp]
lemma gelfandDualityMaximal_inverse :
    gelfandDualityMaximal.{u}.inverse = maximalSpectrumFunctor := rfl

/-- `ALGD-C0-EQUIV-03` (例 3, p.5).
Gelfand–Naimark: `CptHaus^op ≃ C*-Alg`, where `CptHaus` is the category of compact Hausdorff
spaces and continuous maps and `C*-Alg` is the category of unital commutative C*-algebras and
their unital star-algebra homomorphisms. For the functors of the preceding prose,
`F = functionAlgebra` (`F(X) = C(X, ℂ)` and `F f (g) = g ∘ f`) and `G = maximalSpectrumFunctor`
(the maximal ideals with the Zariski topology), there are natural isomorphisms `GF ≅ id` and
`FG ≅ id`.

The equivalence is `gelfandDualityMaximal`. It comes from `gelfandDuality`, which uses the
character space, along the kernel homeomorphism `kerHomeo`. -/
theorem gelfand_naimark :
    Nonempty (CompHaus.{u}ᵒᵖ ≌ CommCStarAlgCat.{u}) ∧
      Nonempty (functionAlgebra.{u} ⋙ maximalSpectrumFunctor.{u} ≅ 𝟭 CompHaus.{u}ᵒᵖ) ∧
      Nonempty (maximalSpectrumFunctor.{u} ⋙ functionAlgebra.{u} ≅ 𝟭 CommCStarAlgCat.{u}) :=
  ⟨⟨gelfandDualityMaximal⟩, ⟨gelfandDualityMaximal.unitIso.symm⟩,
    ⟨gelfandDualityMaximal.counitIso⟩⟩

/-! ## Axiom audit

The verified declaration, the equivalence `gelfandDuality` and the homeomorphism `kerHomeo`
depend only on `propext`, `Classical.choice` and `Quot.sound`. The output is pinned with
`#guard_msgs`, so `lake build` fails if it changes. -/

/-- info: 'ProjectEpisteme.AlgD.CatEquivalence.Gelfand.gelfand_naimark' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ProjectEpisteme.AlgD.CatEquivalence.Gelfand.gelfand_naimark

/-- info: 'ProjectEpisteme.AlgD.CatEquivalence.Gelfand.gelfandDuality' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ProjectEpisteme.AlgD.CatEquivalence.Gelfand.gelfandDuality

/-- info: 'ProjectEpisteme.AlgD.CatEquivalence.Gelfand.kerHomeo' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ProjectEpisteme.AlgD.CatEquivalence.Gelfand.kerHomeo

end ProjectEpisteme.AlgD.CatEquivalence.Gelfand
