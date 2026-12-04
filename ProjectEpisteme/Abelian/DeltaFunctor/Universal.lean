/-
Copyright (c) 2026 Masahiko G. Yamada. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import ProjectEpisteme.Abelian.DeltaFunctor.Basic
public import ProjectEpisteme.Abelian.DeltaFunctor.Effaceable

/-!
# Exact δ-functors that are effaceable in positive degrees are universal

Library layer of the Abelian track: the direct part of Proposition 2.2.1 of Grothendieck's
Tôhoku paper.

Source: A. Grothendieck, "Sur quelques points d'algèbre homologique", Tôhoku Math. J. 9 (1957),
in the English translation of M. Barr, "Some aspects of homological algebra", §2.2,
Proposition 2.2.1 and its proof, pp. 22–23. Ledger: `docs/ledger/tohoku/TOHOKU.md`.

The source proves that an exact ∂-functor `T` between abelian categories whose components `Tⁱ`
are effaceable for `i > 0` is universal. Its proof treats the degrees 0 and 1: for a natural
transformation `f⁰ : T⁰ ⟶ T'⁰` to a ∂-functor `T'` it constructs the unique `f¹ : T¹ ⟶ T'¹`
that commutes with the connecting morphisms. It takes an exact sequence
`0 ⟶ A ⟶ M ⟶ A′ ⟶ 0` such that `T¹(A) ⟶ T¹(M)` is zero, observes that `∂ : T⁰(A′) ⟶ T¹(A)` is
then an epimorphism, defines `f¹(A)` by passage to the quotient from `f⁰(A′)`, and leaves to
"standard reasoning" that the result does not depend on the sequence, is natural in `A` and
commutes with `∂`. This file carries out that reasoning in every degree.

Call a short exact sequence `S` effacing in degree `n + 1` when `Tⁿ⁺¹(S.f) = 0`.

* `DeltaFunctor.IsExact.descδ`: for an effacing sequence `S`, the morphism
  `Tⁿ⁺¹(S.X₁) ⟶ T'ⁿ⁺¹(S.X₁)` obtained from `fⁿ` by passage to the quotient along the
  epimorphism `∂ : Tⁿ(S.X₃) ⟶ Tⁿ⁺¹(S.X₁)`.
* `DeltaFunctor.IsExact.δ_map_descδ`: its compatibility with a commutative square from the
  monomorphism of any short exact sequence to the one of an effacing sequence.
* `DeltaFunctor.IsExact.descδ_comm`: independence of the effacing sequence and naturality. Two
  effacing sequences `A ⟶ M` and `B ⟶ N` and a morphism `g : A ⟶ B` are compared through the
  effacing sequence `A ⟶ M ⊞ N` with components `A ⟶ M` and `A ⟶ B ⟶ N`.
* `DeltaFunctor.IsExact.existsUnique_succ`: the step from degree `n` to degree `n + 1`. The
  commutation with `∂` for a short exact sequence `0 ⟶ A′ ⟶ A ⟶ A″ ⟶ 0` uses an effacing
  monomorphism `A′ ⟶ M` and the pushout `M ⊔_{A′} A`, into which `A′` embeds by an effacing
  monomorphism.
* `DeltaFunctor.isUniversal_of_effaceable`: Proposition 2.2.1, direct part.

## Choice and computability

`DeltaFunctor.IsExact.descδ` is `noncomputable`: it is a descent along a cokernel, which
mathlib's `ShortComplex.Exact.desc` obtains from chosen homology data. The proof of
`DeltaFunctor.IsExact.existsUnique_succ` chooses, with `Classical.choice`, an effacing
monomorphism for every object, and the proof of `DeltaFunctor.isUniversal_of_effaceable`
chooses the natural transformation of each degree by recursion on the degree. Both results are
propositions, and the morphisms they give do not depend on the choices, by their uniqueness.
The converse part of Proposition 2.2.1 is not in this file.
-/

@[expose] public section

namespace ProjectEpisteme

open CategoryTheory Limits

universe v₁ v₂ u₁ u₂

namespace DeltaFunctor

variable {C : Type u₁} [Category.{v₁} C] [Abelian C] {D : Type u₂} [Category.{v₂} D] [Abelian D]

/-- A monomorphism `u : A ⟶ M` of an abelian category and its cokernel form a short exact
sequence `0 ⟶ A ⟶ M ⟶ coker u ⟶ 0`: the sequence that the proof of Proposition 2.2.1 attaches
to an effacing monomorphism. Tôhoku §2.2, p. 22. -/
theorem shortExact_cokernel {A M : C} (u : A ⟶ M) [Mono u] :
    (ShortComplex.mk u (cokernel.π u) (cokernel.condition u)).ShortExact :=
  .mk' (ShortComplex.exact_of_g_is_cokernel _ (cokernelIsCokernel u)) ‹Mono u› inferInstance

/-- A commutative square from the monomorphism of a short exact sequence `S` to the first
morphism of a short complex `S'` extends to a morphism of short complexes `S ⟶ S'`, because
`S.X₃` is the cokernel of `S.f`. Used in the proof of Proposition 2.2.1, Tôhoku §2.2,
pp. 22–23. -/
theorem exists_shortComplex_hom {S S' : ShortComplex C} (hS : S.ShortExact)
    (a : S.X₁ ⟶ S'.X₁) (b : S.X₂ ⟶ S'.X₂) (comm : a ≫ S'.f = S.f ≫ b) :
    ∃ φ : S ⟶ S', φ.τ₁ = a ∧ φ.τ₂ = b := by
  have := hS.epi_g
  exact ⟨ShortComplex.homMk a b
    (hS.exact.desc (b ≫ S'.g) (by rw [← reassoc_of% comm, S'.zero, comp_zero])) comm
    (hS.exact.g_desc _ _).symm, rfl, rfl⟩

variable {T T' : DeltaFunctor C D} {n : ℕ} {S S' : ShortComplex C}

namespace IsExact

/-- For an exact δ-functor `T` and a short exact sequence `S` with `Tⁿ⁺¹(S.f) = 0`, the
connecting morphism `∂ : Tⁿ(S.X₃) ⟶ Tⁿ⁺¹(S.X₁)` is an epimorphism. Tôhoku §2.2, p. 22. -/
theorem epi_δ (hT : T.IsExact) (hS : S.ShortExact) (h : (T.obj (n + 1)).map S.f = 0) :
    Epi (T.δ hS n) :=
  (hT.δ_map_f_exact hS n).epi_f h

/-- For an exact δ-functor `T`, a natural transformation `f : Tⁿ ⟶ T'ⁿ` to a δ-functor `T'` and
a short exact sequence `S` with `Tⁿ⁺¹(S.f) = 0`, the morphism `Tⁿ⁺¹(S.X₁) ⟶ T'ⁿ⁺¹(S.X₁)`
defined by passage to the quotient along `∂ : Tⁿ(S.X₃) ⟶ Tⁿ⁺¹(S.X₁)` from the composite
`Tⁿ(S.X₃) ⟶ T'ⁿ(S.X₃) ⟶ T'ⁿ⁺¹(S.X₁)`. Tôhoku §2.2, pp. 22–23. -/
noncomputable def descδ (hT : T.IsExact) (f : T.obj n ⟶ T'.obj n) (hS : S.ShortExact)
    (h : (T.obj (n + 1)).map S.f = 0) : (T.obj (n + 1)).obj S.X₁ ⟶ (T'.obj (n + 1)).obj S.X₁ :=
  haveI := hT.epi_δ hS h
  (hT.map_g_δ_exact hS n).desc (f.app S.X₃ ≫ T'.δ hS n) (by
    change (T.obj n).map S.g ≫ f.app S.X₃ ≫ T'.δ hS n = 0
    rw [f.naturality_assoc, T'.map_g_δ, comp_zero])

/-- The morphism `descδ` is determined by the commutative square with the connecting morphisms
of `T` and `T'`. Tôhoku §2.2, pp. 22–23. -/
@[reassoc (attr := simp)]
theorem δ_descδ (hT : T.IsExact) (f : T.obj n ⟶ T'.obj n) (hS : S.ShortExact)
    (h : (T.obj (n + 1)).map S.f = 0) :
    T.δ hS n ≫ hT.descδ f hS h = f.app S.X₃ ≫ T'.δ hS n :=
  have := hT.epi_δ hS h
  (hT.map_g_δ_exact hS n).g_desc _ _

/-- Let `S` be a short exact sequence, `S'` a short exact sequence with `Tⁿ⁺¹(S'.f) = 0` and
`(a, b)` a commutative square from `S.f` to `S'.f`. Then the connecting morphisms of `S` for `T`
and `T'`, followed by `Tⁿ⁺¹(a)` and `T'ⁿ⁺¹(a)`, commute with `fⁿ` and `descδ` of `S'`.
Part of the "standard reasoning" in the proof of Proposition 2.2.1, Tôhoku §2.2, p. 23. -/
theorem δ_map_descδ (hT : T.IsExact) (f : T.obj n ⟶ T'.obj n) (hS : S.ShortExact)
    (hS' : S'.ShortExact) (h' : (T.obj (n + 1)).map S'.f = 0) (a : S.X₁ ⟶ S'.X₁)
    (b : S.X₂ ⟶ S'.X₂) (comm : a ≫ S'.f = S.f ≫ b) :
    T.δ hS n ≫ (T.obj (n + 1)).map a ≫ hT.descδ f hS' h' =
      f.app S.X₃ ≫ T'.δ hS n ≫ (T'.obj (n + 1)).map a := by
  obtain ⟨φ, rfl, -⟩ := exists_shortComplex_hom hS a b comm
  rw [← T.δ_naturality_assoc hS hS' φ n, hT.δ_descδ, ← T'.δ_naturality hS hS' φ n,
    f.naturality_assoc]

/-- The morphisms `descδ` of two short exact sequences `S` and `S'` with `Tⁿ⁺¹(S.f) = 0` and
`Tⁿ⁺¹(S'.f) = 0` commute with `Tⁿ⁺¹(a)` and `T'ⁿ⁺¹(a)` for a commutative square `(a, b)` from
`S.f` to `S'.f`. Part of the "standard reasoning" in the proof of Proposition 2.2.1,
Tôhoku §2.2, p. 23. -/
theorem descδ_naturality (hT : T.IsExact) (f : T.obj n ⟶ T'.obj n) (hS : S.ShortExact)
    (hS' : S'.ShortExact) (h : (T.obj (n + 1)).map S.f = 0)
    (h' : (T.obj (n + 1)).map S'.f = 0) (a : S.X₁ ⟶ S'.X₁) (b : S.X₂ ⟶ S'.X₂)
    (comm : a ≫ S'.f = S.f ≫ b) :
    (T.obj (n + 1)).map a ≫ hT.descδ f hS' h' = hT.descδ f hS h ≫ (T'.obj (n + 1)).map a := by
  have := hT.epi_δ hS h
  rw [← cancel_epi (T.δ hS n), hT.δ_map_descδ f hS hS' h' a b comm, hT.δ_descδ_assoc]

/-- The morphism `descδ` does not depend on the short exact sequence and is natural: for short
exact sequences `S` and `S'` with `Tⁿ⁺¹(S.f) = 0` and `Tⁿ⁺¹(S'.f) = 0` and any morphism
`g : S.X₁ ⟶ S'.X₁`, the morphisms `descδ` of `S` and `S'` commute with `Tⁿ⁺¹(g)` and
`T'ⁿ⁺¹(g)`. The proof compares both sequences with the one of the monomorphism
`S.X₁ ⟶ S.X₂ ⊞ S'.X₂` with components `S.f` and `g ≫ S'.f`. Part of the "standard reasoning"
in the proof of Proposition 2.2.1, Tôhoku §2.2, p. 23. -/
theorem descδ_comm (hT : T.IsExact) (f : T.obj n ⟶ T'.obj n) (hS : S.ShortExact)
    (hS' : S'.ShortExact) (h : (T.obj (n + 1)).map S.f = 0)
    (h' : (T.obj (n + 1)).map S'.f = 0) (g : S.X₁ ⟶ S'.X₁) :
    (T.obj (n + 1)).map g ≫ hT.descδ f hS' h' = hT.descδ f hS h ≫ (T'.obj (n + 1)).map g := by
  have := hS.mono_f
  have : Mono (biprod.lift S.f (g ≫ S'.f)) := mono_of_mono_fac (biprod.lift_fst _ _)
  have hi : (T.obj (n + 1)).map (biprod.lift S.f (g ≫ S'.f)) = 0 := by
    rw [biprod.lift_eq, Functor.map_add, Functor.map_comp, Functor.map_comp, Functor.map_comp,
      h, h', comp_zero, zero_comp, zero_comp, add_zero]
  have hE := shortExact_cokernel (biprod.lift S.f (g ≫ S'.f))
  have e₁ := hT.descδ_naturality f hE hS hi h (𝟙 S.X₁) biprod.fst
    ((Category.id_comp _).trans (biprod.lift_fst _ _).symm)
  have e₂ := hT.descδ_naturality f hE hS' hi h' g biprod.snd (biprod.lift_snd _ _).symm
  simp only [CategoryTheory.Functor.map_id, Category.id_comp, Category.comp_id] at e₁
  rw [e₂, e₁]

/-- The step of the proof of Proposition 2.2.1. Let `T` be an exact δ-functor between abelian
categories with `Tⁿ⁺¹` effaceable, `T'` a δ-functor and `f : Tⁿ ⟶ T'ⁿ` a natural
transformation. Then there is a unique natural transformation `Tⁿ⁺¹ ⟶ T'ⁿ⁺¹` that, with `f`,
commutes with the connecting morphisms of every short exact sequence.
Tôhoku §2.2, pp. 22–23. -/
theorem existsUnique_succ (hT : T.IsExact) (hE : Effaceable (T.obj (n + 1)))
    (T' : DeltaFunctor C D) (f : T.obj n ⟶ T'.obj n) :
    ∃! g : T.obj (n + 1) ⟶ T'.obj (n + 1), ∀ (S : ShortComplex C) (hS : S.ShortExact),
      f.app S.X₃ ≫ T'.δ hS n = T.δ hS n ≫ g.app S.X₁ := by
  choose M u hu hTu using hE
  have hS₀ (A : C) := shortExact_cokernel (u A)
  refine ⟨{ app := fun A => hT.descδ f (hS₀ A) (hTu A)
            naturality := fun A B g => hT.descδ_comm f (hS₀ A) (hS₀ B) (hTu A) (hTu B) g },
    fun S hS => ?_, fun g hg => ?_⟩
  · have := hS.mono_f
    have hj : (T.obj (n + 1)).map (u S.X₁ ≫ pushout.inl (u S.X₁) S.f) = 0 := by
      rw [Functor.map_comp, hTu, zero_comp]
    have hP := shortExact_cokernel (u S.X₁ ≫ pushout.inl (u S.X₁) S.f)
    have e₁ := hT.δ_map_descδ f hS hP hj (𝟙 S.X₁) (pushout.inr (u S.X₁) S.f)
      ((Category.id_comp _).trans pushout.condition)
    have e₂ := hT.descδ_comm f (hS₀ S.X₁) hP (hTu S.X₁) hj (𝟙 S.X₁)
    simp only [CategoryTheory.Functor.map_id, Category.id_comp, Category.comp_id] at e₁ e₂
    rw [← e₁, e₂]
  · ext A
    have := hT.epi_δ (hS₀ A) (hTu A)
    rw [← cancel_epi (T.δ (hS₀ A) n), ← hg _ (hS₀ A), hT.δ_descδ]

end IsExact

/-- `TOHOKU-C2S2-01` (Tôhoku §2.2, Proposition 2.2.1, p. 22; proof on pp. 22–23).
The direct part: an exact δ-functor `T` between abelian categories whose components `Tⁱ` are
effaceable for `i > 0` is universal. -/
theorem isUniversal_of_effaceable (T : DeltaFunctor C D) (hT : T.IsExact)
    (h : ∀ n : ℕ, Effaceable (T.obj (n + 1))) : T.IsUniversal := by
  intro T' f₀
  have step (n : ℕ) (f : T.obj n ⟶ T'.obj n) := hT.existsUnique_succ (h n) T' f
  let app (n : ℕ) : T.obj n ⟶ T'.obj n :=
    Nat.rec (motive := fun n => T.obj n ⟶ T'.obj n) f₀ (fun n f => (step n f).exists.choose) n
  refine ⟨⟨app, fun {S} hS n => (step n (app n)).exists.choose_spec S hS⟩, rfl, fun g hg => ?_⟩
  have key (n : ℕ) : g.app n = app n := by
    induction n with
    | zero => exact hg
    | succ n ih =>
      exact (step n (app n)).unique (fun S hS => by rw [← ih]; exact g.comm hS n)
        (step n (app n)).exists.choose_spec
  exact hom_ext key

end DeltaFunctor

/-! ## Axiom audit -/

/-- info: 'ProjectEpisteme.DeltaFunctor.IsExact.existsUnique_succ' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms DeltaFunctor.IsExact.existsUnique_succ

/-- info: 'ProjectEpisteme.DeltaFunctor.isUniversal_of_effaceable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms DeltaFunctor.isUniversal_of_effaceable

end ProjectEpisteme
