/-
Copyright (c) 2026 Masahiko G. Yamada. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Algebra.Group.Subgroup.Pointwise
public import Mathlib.Data.Int.Cast.Lemmas
public import Mathlib.GroupTheory.PresentedGroup

/-!
# Artin's braid groups

Library layer of the Monoidal track, phase 2B of the design and Phase 1 of the Joyal–Street
roadmap (`docs/Project_Episteme_Joyal_Street_Coherence_Roadmap.md`, §2.1). mathlib has no braid
groups at the pinned revision.

Source: A. Joyal and R. Street, "Braided monoidal categories", Macquarie Mathematics Report
860081 (1986), §2, Example 2 ("The braid category"), pp. 5–8. On p. 5 the source defines the
braid group `B_n` on `n` strings as the fundamental group of the space of `n`-element subsets of
the plane and states its presentation by the generators `τ_1, …, τ_{n-1}` and the relations BG1
and BG2. This file takes the presentation as the definition. The comparison with the fundamental
group is not formalized. Ledger: `docs/ledger/js/JS86.md`.

`BraidGroup n` is the group presented by generators `σ i` for `i : Fin (n - 1)` and the relations

* `σ i * σ j * σ i = σ j * σ i * σ j` when `j = i + 1` (the braid relation), and
* `σ i * σ j = σ j * σ i` when `i + 1 < j` (distant generators commute).

## Conventions

* The index `i : Fin (n - 1)` is zero-based: `σ i` crosses the strands in positions `i` and
  `i + 1` of `Fin n`. The source's `τ_1, …, τ_{n-1}` are `σ 0, …, σ (n - 2)`.
* The generators of `BraidGroup 0` and `BraidGroup 1` are indexed by `Fin 0`, because `0 - 1 = 0`
  in `ℕ`. Both groups are trivial.
* The presentation fixes no geometric orientation. Which of `σ i` and `(σ i)⁻¹` is the positive
  crossing is a choice of the braiding in the colored braid category and is made there.
* Strand counts that are equal but not definitionally equal are compared by `BraidGroup.cast`,
  the isomorphism that renames the generators, in place of a transport along the equality of
  types.

## Main declarations

* `BraidGroup n`, `BraidGroup.σ`, `BraidGroup.braid_rel`, `BraidGroup.comm_rel`.
* `BraidGroup.lift` and `BraidGroup.liftEquiv`: the universal property of the presentation.
* `BraidGroup.induction_on`: induction over products of generators and their inverses.
* `BraidGroup.subsingleton_of_le_one`: `B_0` and `B_1` are trivial.
* `BraidGroup.twoEquivInt`: `B_2 ≃* Multiplicative ℤ`.
* `BraidGroup.expSum`: the exponent sum `B_n →* Multiplicative ℤ`, which separates `σ i * σ i`
  from `1` for every `n`.

## Size, choice and computability

`BraidGroup n : Type`. No definition of the braid modules is marked `noncomputable`. The key
declarations depend on `propext`, `Classical.choice` and `Quot.sound`, through mathlib's free
groups and quotient groups; the `#guard_msgs` commands at the end of each module pin this.
-/

@[expose] public section

namespace ProjectEpisteme

/-- The relators of Artin's presentation of the braid group on `n` strands, as words in the free
group on `Fin (n - 1)`: the braid relator for adjacent generators and the commutator for distant
ones. -/
inductive ArtinRelator (n : ℕ) : FreeGroup (Fin (n - 1)) → Prop
  | braid (i j : Fin (n - 1)) (h : i.val + 1 = j.val) :
      ArtinRelator n (FreeGroup.of i * FreeGroup.of j * FreeGroup.of i *
        (FreeGroup.of j * FreeGroup.of i * FreeGroup.of j)⁻¹)
  | comm (i j : Fin (n - 1)) (h : i.val + 1 < j.val) :
      ArtinRelator n (FreeGroup.of i * FreeGroup.of j * (FreeGroup.of j * FreeGroup.of i)⁻¹)

/-- `JS86-S2-D02` (Joyal–Street 1986, §2, Example 2, p. 5).
The braid group `B_n` on `n` strings by its presentation: the group with generators `σ i`,
`i : Fin (n - 1)`, and the relators `ArtinRelator n`, which are the source's relations BG1 and
BG2. -/
def BraidGroup (n : ℕ) : Type :=
  PresentedGroup {r | ArtinRelator n r}

namespace BraidGroup

variable {n : ℕ}

instance instGroup (n : ℕ) : Group (BraidGroup n) :=
  inferInstanceAs (Group (PresentedGroup {r | ArtinRelator n r}))

instance instInhabited (n : ℕ) : Inhabited (BraidGroup n) := ⟨1⟩

/-- The Artin generator `σ i`, which crosses the strands in positions `i` and `i + 1`. -/
def σ (i : Fin (n - 1)) : BraidGroup n :=
  PresentedGroup.of i

/-- Relation BG1 of Joyal–Street 1986, §2, Example 2, p. 5: the braid relation
`σ_i σ_{i+1} σ_i = σ_{i+1} σ_i σ_{i+1}`. -/
theorem braid_rel (i j : Fin (n - 1)) (h : i.val + 1 = j.val) :
    σ i * σ j * σ i = σ j * σ i * σ j := by
  have key := PresentedGroup.one_of_mem (rels := {r | ArtinRelator n r})
    (ArtinRelator.braid i j h)
  rw [map_mul, map_inv, mul_inv_eq_one] at key
  simp only [map_mul] at key
  exact key

/-- Relation BG2 of Joyal–Street 1986, §2, Example 2, p. 5: distant generators commute,
`σ_i σ_j = σ_j σ_i` when `i + 1 < j`. `commute_σ` covers both orders of the indices. -/
theorem comm_rel (i j : Fin (n - 1)) (h : i.val + 1 < j.val) :
    σ i * σ j = σ j * σ i := by
  have key := PresentedGroup.one_of_mem (rels := {r | ArtinRelator n r})
    (ArtinRelator.comm i j h)
  rw [map_mul, map_inv, mul_inv_eq_one] at key
  simp only [map_mul] at key
  exact key

/-- Generators whose indices differ by at least two commute, in either order of the indices. -/
theorem commute_σ (i j : Fin (n - 1)) (h : i.val + 1 < j.val ∨ j.val + 1 < i.val) :
    Commute (σ i) (σ j) := by
  rcases h with h | h
  · exact comm_rel i j h
  · exact (comm_rel j i h).symm

/-- The generators generate `B_n`. -/
theorem closure_range_σ (n : ℕ) :
    Subgroup.closure (Set.range (σ : Fin (n - 1) → BraidGroup n)) = ⊤ :=
  PresentedGroup.closure_range_of _

/-- Induction over `B_n`: a property that holds for `1`, for the generators, for products and
for inverses holds for every braid. -/
@[elab_as_elim]
theorem induction_on {motive : BraidGroup n → Prop} (b : BraidGroup n)
    (one : motive 1) (σ : ∀ i : Fin (n - 1), motive (σ i))
    (mul : ∀ a b : BraidGroup n, motive a → motive b → motive (a * b))
    (inv : ∀ a : BraidGroup n, motive a → motive a⁻¹) : motive b := by
  have hb : b ∈ Subgroup.closure (Set.range (BraidGroup.σ : Fin (n - 1) → BraidGroup n)) := by
    rw [closure_range_σ]
    exact Subgroup.mem_top b
  induction hb using Subgroup.closure_induction with
  | mem x hx =>
    obtain ⟨i, rfl⟩ := hx
    exact σ i
  | one => exact one
  | mul x y _ _ hx hy => exact mul x y hx hy
  | inv x _ hx => exact inv x hx

/-- Induction over `B_n` along words: a property that holds for `1` and passes from `a` to
`a * σ i` and to `a * (σ i)⁻¹` holds for every braid. It needs no step for inverses, so it applies
to properties of a homomorphism into a monoid. -/
@[elab_as_elim]
theorem induction_on' {motive : BraidGroup n → Prop} (b : BraidGroup n) (one : motive 1)
    (mul_σ : ∀ (a : BraidGroup n) (i : Fin (n - 1)), motive a → motive (a * σ i))
    (mul_σ_inv : ∀ (a : BraidGroup n) (i : Fin (n - 1)), motive a → motive (a * (σ i)⁻¹)) :
    motive b := by
  have hb : b ∈ Subgroup.closure (Set.range (BraidGroup.σ : Fin (n - 1) → BraidGroup n)) := by
    rw [closure_range_σ]
    exact Subgroup.mem_top b
  induction hb using Subgroup.closure_induction_right with
  | one => exact one
  | mul_right x _ y hy hx =>
    obtain ⟨i, rfl⟩ := hy
    exact mul_σ x i hx
  | mul_inv_cancel x _ y hy hx =>
    obtain ⟨i, rfl⟩ := hy
    exact mul_σ_inv x i hx

/-- Homomorphisms from `B_n` to a monoid are equal when they agree on the generators: the image
of the inverse of a generator is the inverse of its image. -/
theorem monoidHom_ext {M : Type*} [Monoid M] {φ ψ : BraidGroup n →* M}
    (h : ∀ i : Fin (n - 1), φ (σ i) = ψ (σ i)) : φ = ψ := by
  ext b
  induction b using induction_on' with
  | one => rw [map_one, map_one]
  | mul_σ a i ih => rw [map_mul, map_mul, ih, h i]
  | mul_σ_inv a i ih =>
    have hinv : φ (σ i)⁻¹ = ψ (σ i)⁻¹ :=
      left_inv_eq_right_inv (by rw [← map_mul, inv_mul_cancel, map_one])
        (by rw [h i, ← map_mul, mul_inv_cancel, map_one])
    rw [map_mul, map_mul, ih, hinv]

section lift

variable {G : Type*} [Group G]

/-- The universal property of the presentation: elements `f i` of a group that satisfy the braid
relation and commute at a distance define a homomorphism from `B_n`. -/
def lift (f : Fin (n - 1) → G)
    (braid : ∀ i j : Fin (n - 1), i.val + 1 = j.val → f i * f j * f i = f j * f i * f j)
    (comm : ∀ i j : Fin (n - 1), i.val + 1 < j.val → f i * f j = f j * f i) :
    BraidGroup n →* G :=
  PresentedGroup.toGroup (f := f) (rels := {r | ArtinRelator n r}) (by
    rintro r (⟨i, j, h⟩ | ⟨i, j, h⟩)
    · simp only [map_mul, map_inv, FreeGroup.lift_apply_of, mul_inv_eq_one]
      exact braid i j h
    · simp only [map_mul, map_inv, FreeGroup.lift_apply_of, mul_inv_eq_one]
      exact comm i j h)

@[simp]
theorem lift_σ (f : Fin (n - 1) → G)
    (braid : ∀ i j : Fin (n - 1), i.val + 1 = j.val → f i * f j * f i = f j * f i * f j)
    (comm : ∀ i j : Fin (n - 1), i.val + 1 < j.val → f i * f j = f j * f i) (i : Fin (n - 1)) :
    lift f braid comm (σ i) = f i :=
  PresentedGroup.toGroup.of _

/-- Homomorphisms from `B_n` are equal when they agree on the generators. -/
@[ext]
theorem hom_ext {φ ψ : BraidGroup n →* G} (h : ∀ i : Fin (n - 1), φ (σ i) = ψ (σ i)) :
    φ = ψ :=
  PresentedGroup.ext h

/-- The universal property of the presentation as a bijection: homomorphisms from `B_n` to `G`
correspond to families in `G` that satisfy the two Artin relations. -/
def liftEquiv :
    {f : Fin (n - 1) → G //
      (∀ i j : Fin (n - 1), i.val + 1 = j.val → f i * f j * f i = f j * f i * f j) ∧
      (∀ i j : Fin (n - 1), i.val + 1 < j.val → f i * f j = f j * f i)} ≃
    (BraidGroup n →* G) where
  toFun f := lift f.1 f.2.1 f.2.2
  invFun φ := ⟨fun i ↦ φ (σ i),
    fun i j h ↦ by simp only [← map_mul, braid_rel i j h],
    fun i j h ↦ by simp only [← map_mul, comm_rel i j h]⟩
  left_inv f := by
    ext i
    simp
  right_inv φ := by
    ext i
    simp

end lift

/-! ## Change of the strand count along an equality -/

/-- The isomorphism `B_m ≃* B_n` for `m = n`. It renames the generators, so that statements
about strand counts such as `(m + n) + p` and `m + (n + p)` need no transport of elements. -/
def cast {m n : ℕ} (h : m = n) : BraidGroup m ≃* BraidGroup n :=
  h ▸ MulEquiv.refl (BraidGroup m)

@[simp]
theorem cast_rfl (b : BraidGroup n) : cast rfl b = b :=
  rfl

@[simp]
theorem cast_σ {m n : ℕ} (h : m = n) (i : Fin (m - 1)) :
    cast h (σ i) = σ (Fin.cast (congrArg (· - 1) h) i) := by
  subst h
  rfl

@[simp]
theorem cast_symm {m n : ℕ} (h : m = n) : (cast h).symm = cast h.symm := by
  subst h
  rfl

@[simp]
theorem cast_cast {m n p : ℕ} (h : m = n) (h' : n = p) (b : BraidGroup m) :
    cast h' (cast h b) = cast (h.trans h') b := by
  subst h h'
  rfl

/-! ## Small strand counts -/

/-- `B_0` and `B_1` are trivial: they have no generators (roadmap §2.1). -/
theorem subsingleton_of_le_one (h : n ≤ 1) : Subsingleton (BraidGroup n) := by
  have : IsEmpty (Fin (n - 1)) := by
    have h0 : n - 1 = 0 := by omega
    rw [h0]
    infer_instance
  refine ⟨fun a b ↦ ?_⟩
  obtain ⟨x, rfl⟩ := PresentedGroup.mk_surjective _ a
  obtain ⟨y, rfl⟩ := PresentedGroup.mk_surjective _ b
  rw [Subsingleton.elim x y]

instance : Subsingleton (BraidGroup 0) := subsingleton_of_le_one (Nat.zero_le 1)

instance : Subsingleton (BraidGroup 1) := subsingleton_of_le_one le_rfl

instance : Unique (BraidGroup 0) := Unique.mk' _

instance : Unique (BraidGroup 1) := Unique.mk' _

/-- The exponent sum `B_n →* Multiplicative ℤ`, which sends every generator to `1 : ℤ`. Both
Artin relations hold in a commutative group, so the map exists for every `n`. -/
def expSum (n : ℕ) : BraidGroup n →* Multiplicative ℤ :=
  lift (fun _ ↦ Multiplicative.ofAdd 1) (fun _ _ _ ↦ rfl) (fun _ _ _ ↦ rfl)

@[simp]
theorem expSum_σ (i : Fin (n - 1)) : expSum n (σ i) = Multiplicative.ofAdd 1 :=
  lift_σ _ _ _ i

/-- The double crossing `σ i * σ i` is not the identity of `B_n`: its exponent sum is `2`. The
source states the case `n = 2` on p. 8 (`τ_1 τ_1 ≠ 1_2`) without proof. -/
theorem σ_mul_σ_ne_one (i : Fin (n - 1)) : σ i * σ i ≠ 1 := by
  intro h
  have key := congrArg (fun b ↦ Multiplicative.toAdd (expSum n b)) h
  simp at key

/-- A generator is not the identity. -/
theorem σ_ne_one (i : Fin (n - 1)) : σ i ≠ 1 := by
  intro h
  have key := congrArg (fun b ↦ Multiplicative.toAdd (expSum n b)) h
  simp at key

/-- The generator of `B_2`. -/
abbrev σ₀ : BraidGroup 2 :=
  σ ⟨0, Nat.one_pos⟩

/-- `B_2 ≃* Multiplicative ℤ` (roadmap §2.1): the group has one generator and no relations, and
the isomorphism is the exponent sum. -/
def twoEquivInt : BraidGroup 2 ≃* Multiplicative ℤ :=
  MonoidHom.toMulEquiv (expSum 2) (zpowersHom (BraidGroup 2) σ₀)
    (by
      ext i
      obtain rfl : i = ⟨0, Nat.one_pos⟩ := Fin.ext (by omega)
      change zpowersHom (BraidGroup 2) σ₀ (expSum 2 σ₀) = σ₀
      rw [expSum_σ, zpowersHom_apply, toAdd_ofAdd, zpow_one])
    (by
      ext
      simp)

@[simp]
theorem twoEquivInt_σ₀ : twoEquivInt σ₀ = Multiplicative.ofAdd 1 :=
  expSum_σ (n := 2) ⟨0, Nat.one_pos⟩

@[simp]
theorem twoEquivInt_symm_ofAdd_one : twoEquivInt.symm (Multiplicative.ofAdd 1) = σ₀ := by
  rw [MulEquiv.symm_apply_eq, twoEquivInt_σ₀]

end BraidGroup

/-! ## Axiom audit -/

/-- info: 'ProjectEpisteme.BraidGroup.liftEquiv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms BraidGroup.liftEquiv

/-- info: 'ProjectEpisteme.BraidGroup.twoEquivInt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms BraidGroup.twoEquivInt

/-- info: 'ProjectEpisteme.BraidGroup.σ_mul_σ_ne_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms BraidGroup.σ_mul_σ_ne_one

end ProjectEpisteme
