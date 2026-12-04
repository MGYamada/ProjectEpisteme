/-
Copyright (c) 2026 Masahiko G. Yamada. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.GroupTheory.NoncommCoprod
public import ProjectEpisteme.Braid.Permutation

/-!
# Juxtaposition of braids

Library layer of the Monoidal track, phase 2B of the design and Phase 1 of the Joyal–Street
roadmap (§2.1).

Source: A. Joyal and R. Street, "Braided monoidal categories", Macquarie Mathematics Report
860081 (1986), §2, Example 2 ("The braid category"), pp. 5–8. On p. 6 the source defines
homomorphisms `h : B_m → B_{m+n}` and `k : B_n → B_{m+n}` by `h(τ_i) = τ_i` and
`k(τ_i) = τ_{m+i}`, observes that by BG2 the image of `h` commutes with the image of `k`, and
calls the homomorphism `ξ + η = h(ξ) k(η)` addition of braids. It is juxtaposition of diagrams,
and it is the tensor product of the braid category on arrows. Ledger: `docs/ledger/js/JS86.md`.

## Main declarations

* `BraidGroup.shift s h : BraidGroup k →* BraidGroup N` places a braid on `k` strands on the
  positions `s, …, s + k - 1` of `N` strands; `h : s + k ≤ N`. It sends `σ i` to `σ (s + i)`.
* `BraidGroup.commute_shift_shift`: braids placed on disjoint blocks of positions commute. This
  is where the relation "distant generators commute" is used.
* `BraidGroup.juxtHom m n : BraidGroup m × BraidGroup n →* BraidGroup (m + n)` and
  `BraidGroup.juxt a b`: juxtaposition, with `juxt_mul` (the interchange law), `juxt_assoc`,
  `juxt_zero_left` and `juxt_zero_right`.
* `BraidGroup.toPerm_juxt_castAdd` and `BraidGroup.toPerm_juxt_natAdd`: the permutation of
  `juxt a b` is that of `a` on the first `m` positions and that of `b` on the last `n`.

## Conventions

`(m + n) + p` and `m + (n + p)` are different strand counts for Lean, and so are `0 + n` and
`n`. Associativity and the left unit law are stated through `BraidGroup.cast`. `m + 0` reduces to
`m`, so the right unit law needs no cast.
-/

@[expose] public section

namespace ProjectEpisteme

namespace BraidGroup

variable {k N : ℕ}

/-! ## Braids on a block of positions -/

/-- `JS86-S2-D03` (Joyal–Street 1986, §2, Example 2, p. 6).
The homomorphism `B_k →* B_N` that places a braid on the `k` positions starting at `s`. It
sends the generator `σ i` to `σ (s + i)`. The source's `h : B_m → B_{m+n}` is `shift 0` and its
`k : B_n → B_{m+n}` is `shift m`. -/
def shift (s : ℕ) (h : s + k ≤ N) : BraidGroup k →* BraidGroup N :=
  lift (fun i ↦ σ ⟨s + i.val, by omega⟩)
    (fun i j hij ↦ braid_rel _ _ (by change s + i.val + 1 = s + j.val; omega))
    (fun i j hij ↦ comm_rel _ _ (by change s + i.val + 1 < s + j.val; omega))

@[simp]
theorem shift_σ (s : ℕ) (h : s + k ≤ N) (i : Fin (k - 1)) :
    shift s h (σ i) = σ ⟨s + i.val, by omega⟩ :=
  lift_σ _ _ _ i

/-- Two generators with equal indices are equal. -/
theorem σ_congr {i j : Fin (N - 1)} (h : i.val = j.val) : σ i = σ j :=
  congrArg σ (Fin.ext h)

theorem shift_shift {M : ℕ} (s : ℕ) (h : s + k ≤ N) (t : ℕ) (h' : t + N ≤ M)
    (b : BraidGroup k) : shift t h' (shift s h b) = shift (t + s) (by omega) b := by
  have key : (shift t h').comp (shift s h) = shift (t + s) (by omega) := by
    ext i
    rw [MonoidHom.comp_apply, shift_σ, shift_σ, shift_σ]
    exact σ_congr (Nat.add_assoc t s i.val).symm
  exact DFunLike.congr_fun key b

@[simp]
theorem shift_zero (h : 0 + k ≤ k) (b : BraidGroup k) : shift 0 h b = b := by
  have key : shift 0 h = MonoidHom.id (BraidGroup k) := by
    ext i
    rw [shift_σ, MonoidHom.id_apply]
    exact σ_congr (Nat.zero_add i.val)
  exact DFunLike.congr_fun key b

theorem cast_shift {N' : ℕ} (e : N = N') (s : ℕ) (h : s + k ≤ N) (b : BraidGroup k) :
    cast e (shift s h b) = shift s (e ▸ h) b := by
  subst e
  rfl

theorem shift_cast {k' : ℕ} (e : k = k') (s : ℕ) (h : s + k' ≤ N) (b : BraidGroup k) :
    shift s h (cast e b) = shift s (e ▸ h) b := by
  subst e
  rfl

/-- Braids with equal offsets are equal, whatever the proofs of the bounds. -/
theorem shift_congr {s t : ℕ} (e : s = t) (h : s + k ≤ N) (b : BraidGroup k) :
    shift s h b = shift t (e ▸ h) b := by
  subst e
  rfl

/-- `JS86-S2-R01` (Joyal–Street 1986, §2, Example 2, p. 6).
Braids on disjoint blocks of positions commute: if the block of `a` ends where the block of `b`
starts, or earlier, then `a` and `b` commute in `B_N`. -/
theorem commute_shift_shift {k' : ℕ} (s : ℕ) (h : s + k ≤ N) (t : ℕ) (h' : t + k' ≤ N)
    (hst : s + k ≤ t) (a : BraidGroup k) (b : BraidGroup k') :
    Commute (shift s h a) (shift t h' b) := by
  induction a using induction_on with
  | one => rw [map_one]; exact Commute.one_left _
  | σ i =>
    induction b using induction_on with
    | one => rw [map_one]; exact Commute.one_right _
    | σ j =>
      rw [shift_σ, shift_σ]
      exact commute_σ _ _ (Or.inl (by change s + i.val + 1 < t + j.val; omega))
    | mul x y hx hy => rw [map_mul]; exact hx.mul_right hy
    | inv x hx => rw [map_inv]; exact hx.inv_right
  | mul x y hx hy => rw [map_mul]; exact hx.mul_left hy
  | inv x hx => rw [map_inv]; exact hx.inv_left

/-! ## Juxtaposition -/

section juxt

variable {m n p : ℕ}

/-- `JS86-S2-D04` (Joyal–Street 1986, §2, Example 2, p. 6).
Addition of braids as a homomorphism `B_m × B_n →* B_{m+n}`: the first braid on the first
`m` positions and the second on the last `n`. -/
def juxtHom (m n : ℕ) : BraidGroup m × BraidGroup n →* BraidGroup (m + n) :=
  (shift 0 (by omega) : BraidGroup m →* BraidGroup (m + n)).noncommCoprod
    (shift m le_rfl) (commute_shift_shift 0 _ m _ (Nat.le_of_eq (Nat.zero_add m)))

/-- The juxtaposition `a ⊕ b` of two braids: `a` on the first `m` positions and `b` on the last
`n`. -/
def juxt (a : BraidGroup m) (b : BraidGroup n) : BraidGroup (m + n) :=
  juxtHom m n (a, b)

theorem juxt_eq (a : BraidGroup m) (b : BraidGroup n) :
    juxt a b = shift 0 (by omega) a * shift m le_rfl b :=
  rfl

/-- The interchange law: juxtaposition is a homomorphism in both arguments together, so
`(a * a') ⊕ (b * b') = (a ⊕ b) * (a' ⊕ b')`. -/
theorem juxt_mul (a a' : BraidGroup m) (b b' : BraidGroup n) :
    juxt (a * a') (b * b') = juxt a b * juxt a' b' :=
  map_mul (juxtHom m n) (a, b) (a', b')

@[simp]
theorem juxt_one : juxt (1 : BraidGroup m) (1 : BraidGroup n) = 1 :=
  map_one (juxtHom m n)

theorem juxt_inv (a : BraidGroup m) (b : BraidGroup n) : juxt a⁻¹ b⁻¹ = (juxt a b)⁻¹ :=
  map_inv (juxtHom m n) (a, b)

theorem juxt_one_right (a : BraidGroup m) :
    juxt a (1 : BraidGroup n) = shift 0 (by omega) a := by
  rw [juxt_eq, map_one, mul_one]

theorem juxt_one_left (b : BraidGroup n) : juxt (1 : BraidGroup m) b = shift m le_rfl b := by
  rw [juxt_eq, map_one, one_mul]

/-- A juxtaposition placed among more strands: the first braid starts at the position `s`, and
the second where the block of the first ends. -/
theorem shift_juxt (s : ℕ) (h : s + (m + n) ≤ N) (a : BraidGroup m) (b : BraidGroup n) :
    shift s h (juxt a b) = shift s (by omega) a * shift (s + m) (by omega) b := by
  rw [juxt_eq, map_mul, shift_shift, shift_shift]
  rfl

/-- Juxtaposition commutes with the renaming of generators along equalities of the two strand
counts. -/
theorem cast_juxt {m' n' : ℕ} (hm : m = m') (hn : n = n') (a : BraidGroup m)
    (b : BraidGroup n) :
    cast (congrArg₂ (· + ·) hm hn) (juxt a b) = juxt (cast hm a) (cast hn b) := by
  subst hm hn
  rfl

/-- A braid on the left block commutes with a braid on the right block. -/
theorem juxt_comm (a : BraidGroup m) (b : BraidGroup n) :
    juxt a (1 : BraidGroup n) * juxt (1 : BraidGroup m) b =
      juxt (1 : BraidGroup m) b * juxt a (1 : BraidGroup n) := by
  rw [juxt_one_right, juxt_one_left]
  exact commute_shift_shift 0 _ m _ (Nat.le_of_eq (Nat.zero_add m)) a b

/-- Juxtaposition is associative, up to the renaming of generators between `(m + n) + p` and
`m + (n + p)` strands. -/
theorem juxt_assoc (a : BraidGroup m) (b : BraidGroup n) (c : BraidGroup p) :
    cast (Nat.add_assoc m n p) (juxt (juxt a b) c) = juxt a (juxt b c) := by
  simp only [juxt_eq, map_mul, cast_shift, shift_shift, mul_assoc, Nat.zero_add, Nat.add_zero]

/-- The braid on no strands is a right unit for juxtaposition. -/
theorem juxt_zero_right (a : BraidGroup m) (z : BraidGroup 0) : juxt a z = a := by
  obtain rfl : z = 1 := Subsingleton.elim _ _
  rw [juxt_one_right]
  exact shift_zero _ a

/-- The braid on no strands is a left unit for juxtaposition, up to the renaming of generators
between `0 + n` and `n` strands. -/
theorem juxt_zero_left (z : BraidGroup 0) (b : BraidGroup n) :
    cast (Nat.zero_add n) (juxt z b) = b := by
  obtain rfl : z = 1 := Subsingleton.elim _ _
  rw [juxt_one_left, cast_shift]
  exact shift_zero _ b

end juxt

/-! ## The permutation of a braid on a block -/

theorem toPerm_shift_apply_of_lt (s : ℕ) (h : s + k ≤ N) (b : BraidGroup k) (x : Fin N)
    (hx : x.val < s) : toPerm N (shift s h b) x = x := by
  induction b using induction_on generalizing x with
  | one => simp
  | σ i =>
    rw [shift_σ]
    exact toPerm_σ_apply_of_ne _ x (by change x.val ≠ s + i.val; omega)
      (by change x.val ≠ s + i.val + 1; omega)
  | mul a b ha hb => rw [map_mul, map_mul, Equiv.Perm.mul_apply, hb x hx, ha x hx]
  | inv a ha => rw [map_inv, map_inv, Equiv.Perm.inv_eq_iff_eq, ha x hx]

theorem toPerm_shift_apply_of_ge (s : ℕ) (h : s + k ≤ N) (b : BraidGroup k) (x : Fin N)
    (hx : s + k ≤ x.val) : toPerm N (shift s h b) x = x := by
  induction b using induction_on generalizing x with
  | one => simp
  | σ i =>
    rw [shift_σ]
    exact toPerm_σ_apply_of_ne _ x (by change x.val ≠ s + i.val; omega)
      (by change x.val ≠ s + i.val + 1; omega)
  | mul a b ha hb => rw [map_mul, map_mul, Equiv.Perm.mul_apply, hb x hx, ha x hx]
  | inv a ha => rw [map_inv, map_inv, Equiv.Perm.inv_eq_iff_eq, ha x hx]

theorem toPerm_shift_apply_val (s : ℕ) (h : s + k ≤ N) (b : BraidGroup k) (x : Fin k) :
    (toPerm N (shift s h b) ⟨s + x.val, by omega⟩).val = s + (toPerm k b x).val := by
  induction b using induction_on generalizing x with
  | one => simp
  | σ i =>
    simp only [shift_σ, toPerm_σ, adjSwap, Equiv.swap_apply_def, Fin.ext_iff]
    split_ifs <;> first | rfl | omega
  | mul a b ha hb =>
    simp only [map_mul, Equiv.Perm.mul_apply]
    have e : toPerm N (shift s h b) ⟨s + x.val, by omega⟩ =
        ⟨s + (toPerm k b x).val, by omega⟩ := Fin.ext (hb x)
    rw [e, ha]
  | inv a ha =>
    simp only [map_inv]
    have e : (toPerm N (shift s h a))⁻¹ ⟨s + x.val, by omega⟩ =
        ⟨s + ((toPerm k a)⁻¹ x).val, by omega⟩ := by
      rw [Equiv.Perm.inv_eq_iff_eq]
      apply Fin.ext
      rw [ha]
      change s + x.val = s + (toPerm k a ((toPerm k a)⁻¹ x)).val
      rw [show toPerm k a ((toPerm k a)⁻¹ x) = x from (toPerm k a).apply_symm_apply x]
    rw [e]

/-- The permutation of a braid placed at offset `s` acts on the block by the permutation of the
braid: position `s + x` goes to position `s + toPerm k b x`. -/
theorem toPerm_shift_apply (s : ℕ) (h : s + k ≤ N) (b : BraidGroup k) (x : Fin k) :
    toPerm N (shift s h b) ⟨s + x.val, by omega⟩ = ⟨s + (toPerm k b x).val, by omega⟩ :=
  Fin.ext (toPerm_shift_apply_val s h b x)

section juxt

variable {m n : ℕ}

/-- On the first `m` positions the permutation of `a ⊕ b` is the permutation of `a`. -/
theorem toPerm_juxt_castAdd (a : BraidGroup m) (b : BraidGroup n) (i : Fin m) :
    toPerm (m + n) (juxt a b) (Fin.castAdd n i) = Fin.castAdd n (toPerm m a i) := by
  rw [juxt_eq, map_mul, Equiv.Perm.mul_apply,
    toPerm_shift_apply_of_lt m _ b _ (by simp)]
  have key := toPerm_shift_apply 0 (by omega : 0 + m ≤ m + n) a i
  simp only [Nat.zero_add] at key
  exact key

/-- On the last `n` positions the permutation of `a ⊕ b` is the permutation of `b`. -/
theorem toPerm_juxt_natAdd (a : BraidGroup m) (b : BraidGroup n) (j : Fin n) :
    toPerm (m + n) (juxt a b) (Fin.natAdd m j) = Fin.natAdd m (toPerm n b j) := by
  rw [juxt_eq, map_mul, Equiv.Perm.mul_apply]
  have key := toPerm_shift_apply m le_rfl b j
  have key' : toPerm (m + n) (shift m le_rfl b) (Fin.natAdd m j) =
      Fin.natAdd m (toPerm n b j) := key
  rw [key']
  exact toPerm_shift_apply_of_ge 0 _ a _ (by simp)

end juxt

end BraidGroup

/-! ## Axiom audit -/

/-- info: 'ProjectEpisteme.BraidGroup.juxtHom' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms BraidGroup.juxtHom

/-- info: 'ProjectEpisteme.BraidGroup.juxt_assoc' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms BraidGroup.juxt_assoc

/-- info: 'ProjectEpisteme.BraidGroup.toPerm_juxt_natAdd' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms BraidGroup.toPerm_juxt_natAdd

end ProjectEpisteme
