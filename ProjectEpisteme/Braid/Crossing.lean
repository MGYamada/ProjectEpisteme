/-
Copyright (c) 2026 Masahiko G. Yamada. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import ProjectEpisteme.Braid.Juxtaposition

/-!
# Block crossings of braids

Library layer of the Monoidal track, phase 2B of the design and Phase 1 of the Joyal–Street
roadmap (§2.1 and §2.2).

Source: A. Joyal and R. Street, "Braided monoidal categories", Macquarie Mathematics Report
860081 (1986), §2, Example 2 ("The braid category"), pp. 5–8. On p. 7 the source defines the
braiding `c_{m,n} : m + n → n + m` of the braid category, which passes the first `m` strings
across the last `n`, by `γ = τ_n τ_{n-1} ⋯ τ_1 ∈ B_{n+1}`, `γ^(p) = 1_p + γ + 1_{m-p-1}` and
`c_{m,n} = γ^(0) γ^(1) ⋯ γ^(m-1)`. It proves naturality and axiom B1 by pictures, obtains B2
from the picture of B1 seen from behind the page, and omits algebraic proofs (pp. 7–8). The
axioms B1 and B2 of a braiding are in §1, p. 2. Ledger: `docs/ledger/js/JS86.md`.

`BraidGroup.crossing m n : BraidGroup (m + n)` is that braid. This file proves, in the braid
groups, the equations that make it a braiding: it is natural for juxtaposition
(`crossing_naturality`) and satisfies both hexagon equations (`crossing_add_right`,
`crossing_add_left`). The colored braid category of phase 2C states them as laws of a braided
monoidal category.

## Construction

The proofs take place in one group `BraidGroup N`, with generators indexed by `ℕ`:

* `gen i` is `σ i` when `i + 1 < N` and `1` otherwise;
* `row s n = gen s * gen (s + 1) * ⋯ * gen (s + n - 1)` passes the strand at position `s` across
  the `n` strands to its right;
* `cross s m n` passes the `m` strands at positions `s, …, s + m - 1` across the next `n`, by
  `cross s (m + 1) n = cross (s + 1) m n * row s n`.

`crossing m n` is `cross 0 m n` in `BraidGroup (m + n)`.

## Conventions

* Products are read in diagrammatic order, as in the colored braid category: in `a * b` the
  braid `a` comes first. `toPerm_crossing_apply` gives the permutation: the word
  `w ∘ toPerm (crossing m n)` reads the last `n` letters of `w : Fin (m + n) → A` first and the
  first `m` letters after them.
* The source writes composites in the order of composition of functions: in its `c_{m,n}` the
  factor `γ^(m-1)` acts first, and in `γ` the factor `τ_1` acts first. Its words are therefore
  the words of this file read from right to left. `row_eq_prod` and `cross_eq_prod` give
  `crossing m n` as the product of `row p n` for `p = m - 1, …, 0`, where
  `row p n = gen p * ⋯ * gen (p + n - 1)` is the source's `γ^(p)` read from right to left. The
  relations BG1 and BG2 are unchanged when both sides are reversed, so reversing words is an
  anti-automorphism of `B_n` and the two conventions describe the same braids.
* The junk value `gen i = 1` for `i + 1 ≥ N` keeps `gen_comm` free of bounds. The braid relation
  `gen_braid` and the lemmas that use it carry the bound they need.
* The presentation fixes no orientation, so `crossing` could be read as either the positive or
  the negative braiding. Replacing every generator by its inverse is an automorphism of `B_n`
  that exchanges the two.

## Main declarations

* `BraidGroup.cross_add_left`, `BraidGroup.cross_add_right`: the two hexagon equations in
  `BraidGroup N`. They use only the relation "distant generators commute".
* `BraidGroup.cross_mul_gen_left`, `BraidGroup.cross_mul_gen_right`: a generator passes through
  a block crossing. They use the braid relation.
* `BraidGroup.crossing`, `BraidGroup.crossing_naturality`, `BraidGroup.crossing_add_right`,
  `BraidGroup.crossing_add_left`, `BraidGroup.toPerm_crossing_apply`.
-/

@[expose] public section

namespace ProjectEpisteme

namespace BraidGroup

variable {N : ℕ}

/-! ## Generators indexed by natural numbers -/

/-- The generator `σ i` of `B_N` for an index `i : ℕ`, and `1` when `i + 1 < N` fails. -/
def gen {N : ℕ} (i : ℕ) : BraidGroup N :=
  if h : i + 1 < N then σ ⟨i, by omega⟩ else 1

theorem gen_of_lt {i : ℕ} (h : i + 1 < N) : (gen i : BraidGroup N) = σ ⟨i, by omega⟩ := by
  simp only [gen, h, ↓reduceDIte]

theorem gen_of_not_lt {i : ℕ} (h : ¬ i + 1 < N) : (gen i : BraidGroup N) = 1 := by
  simp only [gen, h, ↓reduceDIte]

theorem σ_eq_gen (i : Fin (N - 1)) : σ i = gen i.val :=
  (gen_of_lt (by omega)).symm

/-- Distant generators commute. No bound on the indices is needed, because a generator out of
range is `1`. -/
theorem gen_comm {i j : ℕ} (h : i + 1 < j) : Commute (gen i : BraidGroup N) (gen j) := by
  by_cases hj : j + 1 < N
  · rw [gen_of_lt hj, gen_of_lt (by omega)]
    exact commute_σ _ _ (Or.inl h)
  · rw [gen_of_not_lt hj]
    exact Commute.one_right _

/-- The braid relation for adjacent generators that are both in range. -/
theorem gen_braid {i : ℕ} (h : i + 2 < N) :
    (gen i : BraidGroup N) * gen (i + 1) * gen i = gen (i + 1) * gen i * gen (i + 1) := by
  rw [gen_of_lt (by omega : i + 1 < N), gen_of_lt (by omega : i + 1 + 1 < N)]
  exact braid_rel _ _ rfl

theorem shift_gen {k : ℕ} (s : ℕ) (h : s + k ≤ N) {i : ℕ} (hi : i + 1 < k) :
    shift s h (gen i : BraidGroup k) = gen (s + i) := by
  rw [gen_of_lt hi, gen_of_lt (by omega), shift_σ]

theorem cast_gen {N' : ℕ} (e : N = N') (i : ℕ) : cast e (gen i : BraidGroup N) = gen i := by
  subst e
  rfl

/-! ## One strand across a block -/

/-- `row s n = gen s * gen (s + 1) * ⋯ * gen (s + n - 1)`: the strand at position `s` passes
across the `n` strands to its right and ends at position `s + n`. -/
def row {N : ℕ} : ℕ → ℕ → BraidGroup N
  | _, 0 => 1
  | s, n + 1 => gen s * row (s + 1) n

@[simp]
theorem row_zero (s : ℕ) : (row s 0 : BraidGroup N) = 1 :=
  rfl

theorem row_succ (s n : ℕ) : (row s (n + 1) : BraidGroup N) = gen s * row (s + 1) n :=
  rfl

theorem row_succ' (s n : ℕ) : (row s (n + 1) : BraidGroup N) = row s n * gen (s + n) := by
  induction n generalizing s with
  | zero => rw [row_succ, row_zero, row_zero, mul_one, one_mul, Nat.add_zero]
  | succ n ih =>
    rw [row_succ, ih (s + 1), row_succ s n, mul_assoc, Nat.add_right_comm s 1 n, Nat.add_assoc]

theorem row_add (s n p : ℕ) :
    (row s (n + p) : BraidGroup N) = row s n * row (s + n) p := by
  induction n generalizing s with
  | zero => rw [Nat.zero_add, row_zero, one_mul, Nat.add_zero]
  | succ n ih =>
    rw [Nat.add_right_comm n 1 p, row_succ, ih (s + 1), row_succ, mul_assoc,
      Nat.add_right_comm s 1 n, Nat.add_assoc]

theorem commute_gen_row {i s : ℕ} (n : ℕ) (h : i + 1 < s) :
    Commute (gen i : BraidGroup N) (row s n) := by
  induction n generalizing s with
  | zero => exact Commute.one_right _
  | succ n ih => rw [row_succ]; exact (gen_comm h).mul_right (ih (by omega))

theorem commute_row_gen {s j : ℕ} (n : ℕ) (h : s + n < j) :
    Commute (row s n : BraidGroup N) (gen j) := by
  induction n generalizing s with
  | zero => exact Commute.one_left _
  | succ n ih => rw [row_succ]; exact (gen_comm (by omega)).mul_left (ih (by omega))

/-- A generator inside the block passes through `row s n` and comes out one position to the
right. -/
theorem row_mul_gen {s n j : ℕ} (hN : s + n < N) (hs : s ≤ j) (hj : j + 1 < s + n) :
    (row s n : BraidGroup N) * gen j = gen (j + 1) * row s n := by
  induction n generalizing s with
  | zero => omega
  | succ n ih =>
    rcases Nat.eq_or_lt_of_le hs with rfl | hlt
    · obtain ⟨n, rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
      rw [row_succ, row_succ]
      calc gen s * (gen (s + 1) * row (s + 1 + 1) n) * gen s
          = gen s * gen (s + 1) * (row (s + 1 + 1) n * gen s) := by simp only [mul_assoc]
        _ = gen s * gen (s + 1) * (gen s * row (s + 1 + 1) n) := by
          rw [(commute_gen_row n (by omega : s + 1 < s + 1 + 1)).eq]
        _ = gen s * gen (s + 1) * gen s * row (s + 1 + 1) n := by simp only [mul_assoc]
        _ = gen (s + 1) * gen s * gen (s + 1) * row (s + 1 + 1) n := by
          rw [gen_braid (by omega)]
        _ = gen (s + 1) * (gen s * (gen (s + 1) * row (s + 1 + 1) n)) := by
          simp only [mul_assoc]
    · rw [row_succ, mul_assoc, ih (by omega) (by omega) (by omega), ← mul_assoc, ← mul_assoc,
        (gen_comm (by omega : s + 1 < j + 1)).eq]

/-- Two adjacent strands that cross the same block: the generator between them before the
crossing is the generator between them after it. -/
theorem row_mul_row_mul_gen {s n : ℕ} (hN : s + n + 2 ≤ N) :
    (row (s + 1) n : BraidGroup N) * row s n * gen (s + n) =
      gen s * (row (s + 1) n * row s n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hc : Commute (row s n : BraidGroup N) (gen (s + n + 1)) :=
      commute_row_gen n (by omega)
    rw [row_succ' (s + 1) n, row_succ' s n, Nat.add_right_comm s 1 n, ← Nat.add_assoc s n 1]
    calc row (s + 1) n * gen (s + n + 1) * (row s n * gen (s + n)) * gen (s + n + 1)
        = row (s + 1) n * (gen (s + n + 1) * row s n) * (gen (s + n) * gen (s + n + 1)) := by
          simp only [mul_assoc]
      _ = row (s + 1) n * (row s n * gen (s + n + 1)) * (gen (s + n) * gen (s + n + 1)) := by
          rw [hc.eq]
      _ = row (s + 1) n * row s n * (gen (s + n + 1) * gen (s + n) * gen (s + n + 1)) := by
          simp only [mul_assoc]
      _ = row (s + 1) n * row s n * (gen (s + n) * gen (s + n + 1) * gen (s + n)) := by
          rw [gen_braid (by omega)]
      _ = row (s + 1) n * row s n * gen (s + n) * (gen (s + n + 1) * gen (s + n)) := by
          simp only [mul_assoc]
      _ = gen s * (row (s + 1) n * row s n) * (gen (s + n + 1) * gen (s + n)) := by
          rw [ih (by omega)]
      _ = gen s * (row (s + 1) n * (row s n * gen (s + n + 1)) * gen (s + n)) := by
          simp only [mul_assoc]
      _ = gen s * (row (s + 1) n * (gen (s + n + 1) * row s n) * gen (s + n)) := by
          rw [hc.eq]
      _ = gen s * (row (s + 1) n * gen (s + n + 1) * (row s n * gen (s + n))) := by
          simp only [mul_assoc]

theorem shift_row {k : ℕ} (s : ℕ) (h : s + k ≤ N) {t n : ℕ} (ht : t + n < k) :
    shift s h (row t n : BraidGroup k) = row (s + t) n := by
  induction n generalizing t with
  | zero => rw [row_zero, row_zero, map_one]
  | succ n ih =>
    rw [row_succ, row_succ, map_mul, shift_gen s h (by omega), ih (by omega), Nat.add_assoc]

/-! ## A block across a block -/

/-- `cross s m n` passes the `m` strands at positions `s, …, s + m - 1` across the `n` strands at
positions `s + m, …, s + m + n - 1`, by moving the rightmost of the `m` strands first. -/
def cross {N : ℕ} : ℕ → ℕ → ℕ → BraidGroup N
  | _, 0, _ => 1
  | s, m + 1, n => cross (s + 1) m n * row s n

@[simp]
theorem cross_zero (s n : ℕ) : (cross s 0 n : BraidGroup N) = 1 :=
  rfl

theorem cross_succ (s m n : ℕ) :
    (cross s (m + 1) n : BraidGroup N) = cross (s + 1) m n * row s n :=
  rfl

@[simp]
theorem cross_zero_right (s m : ℕ) : (cross s m 0 : BraidGroup N) = 1 := by
  induction m generalizing s with
  | zero => rfl
  | succ m ih => rw [cross_succ, ih, row_zero, mul_one]

theorem cross_one_left (s n : ℕ) : (cross s 1 n : BraidGroup N) = row s n := by
  rw [cross_succ, cross_zero, one_mul]

theorem row_one (s : ℕ) : (row s 1 : BraidGroup N) = gen s := by
  rw [row_succ, row_zero, mul_one]

/-- One strand passes across one strand: a generator. -/
theorem cross_one_one (s : ℕ) : (cross s 1 1 : BraidGroup N) = gen s := by
  rw [cross_one_left, row_one]

/-- One strand passes across two strands. -/
theorem cross_one_two (s : ℕ) : (cross s 1 2 : BraidGroup N) = gen s * gen (s + 1) := by
  rw [cross_one_left, row_succ, row_one]

/-- Two strands pass across one strand, the right one of the two first. -/
theorem cross_two_one (s : ℕ) : (cross s 2 1 : BraidGroup N) = gen (s + 1) * gen s := by
  rw [cross_succ, cross_one_one, row_one]

/-- `row s n` as the product of its generators in increasing order of the index. -/
theorem row_eq_prod (s n : ℕ) :
    (row s n : BraidGroup N) = ((List.range n).map fun q ↦ gen (s + q)).prod := by
  induction n with
  | zero => rfl
  | succ n ih => rw [row_succ', ih, List.range_succ, List.map_append, List.prod_append]; simp

theorem commute_gen_cross {i s : ℕ} (m n : ℕ) (h : i + 1 < s) :
    Commute (gen i : BraidGroup N) (cross s m n) := by
  induction m generalizing s with
  | zero => exact Commute.one_right _
  | succ m ih =>
    rw [cross_succ]
    exact (ih (by omega)).mul_right (commute_gen_row n h)

theorem commute_row_cross {s t : ℕ} (n m p : ℕ) (h : s + n < t) :
    Commute (row s n : BraidGroup N) (cross t m p) := by
  induction n generalizing s with
  | zero => exact Commute.one_left _
  | succ n ih =>
    rw [row_succ]
    exact (commute_gen_cross m p (by omega)).mul_left (ih (by omega))

/-- The hexagon equation for a block that is split on the left (axiom B2 of Joyal–Street 1986,
§1, p. 2, in one braid group): passing `m + p` strands across `n`
is passing the last `p` across first and the first `m` after them. -/
theorem cross_add_left (s m p n : ℕ) :
    (cross s (m + p) n : BraidGroup N) = cross (s + m) p n * cross s m n := by
  induction m generalizing s with
  | zero => rw [Nat.zero_add, cross_zero, mul_one, Nat.add_zero]
  | succ m ih =>
    rw [Nat.add_right_comm m 1 p, cross_succ, ih (s + 1), cross_succ, mul_assoc,
      Nat.add_right_comm s 1 m, Nat.add_assoc]

/-- The hexagon equation for a block that is split on the right (axiom B1 of Joyal–Street 1986,
§1, p. 2, in one braid group): passing `m` strands across `n + p`
is passing them across the first `n` and then across the last `p`. -/
theorem cross_add_right (s m n p : ℕ) :
    (cross s m (n + p) : BraidGroup N) = cross s m n * cross (s + n) m p := by
  induction m generalizing s with
  | zero => rw [cross_zero, cross_zero, cross_zero, mul_one]
  | succ m ih =>
    have hc : Commute (row s n : BraidGroup N) (cross (s + n + 1) m p) :=
      commute_row_cross n m p (by omega)
    rw [cross_succ, ih (s + 1), row_add, cross_succ, cross_succ, Nat.add_right_comm s 1 n]
    calc cross (s + 1) m n * cross (s + n + 1) m p * (row s n * row (s + n) p)
        = cross (s + 1) m n * (cross (s + n + 1) m p * row s n) * row (s + n) p := by
          simp only [mul_assoc]
      _ = cross (s + 1) m n * (row s n * cross (s + n + 1) m p) * row (s + n) p := by
          rw [hc.eq]
      _ = cross (s + 1) m n * row s n * (cross (s + n + 1) m p * row (s + n) p) := by
          simp only [mul_assoc]

/-- The other recursion for `cross`: the leftmost of the `m + 1` strands moves last. -/
theorem cross_succ_left (s m n : ℕ) :
    (cross s (m + 1) n : BraidGroup N) = row (s + m) n * cross s m n := by
  rw [cross_add_left, cross_one_left]

/-- `cross s m n` as the product of the rows `row (s + p) n` for `p = m - 1, …, 0`. -/
theorem cross_eq_prod (s m n : ℕ) :
    (cross s m n : BraidGroup N) =
      ((List.range m).reverse.map fun p ↦ row (s + p) n).prod := by
  induction m with
  | zero => rfl
  | succ m ih => rw [cross_succ_left, ih, List.range_succ, List.reverse_append]; simp

/-- A generator among the `n` strands on the right passes through `cross s m n` and comes out
`m` positions to the right. -/
theorem cross_mul_gen_right {s m n j : ℕ} (hN : s + m + n ≤ N) (hs : s ≤ j)
    (hj : j + 1 < s + n) : (cross s m n : BraidGroup N) * gen j = gen (j + m) * cross s m n := by
  induction m generalizing s j with
  | zero => rw [cross_zero, one_mul, mul_one, Nat.add_zero]
  | succ m ih =>
    rw [cross_succ, mul_assoc, row_mul_gen (by omega) hs hj, ← mul_assoc,
      ih (by omega) (by omega) (by omega), mul_assoc, Nat.add_right_comm j 1 m, Nat.add_assoc]

/-- A generator among the `m` strands on the left passes through `cross s m n` and comes out
`n` positions to the right: `gen i` before the crossing is `gen (i + n)` after it. -/
theorem cross_mul_gen_left {s m n i : ℕ} (hN : s + m + n ≤ N) (hs : s ≤ i)
    (hi : i + 1 < s + m) : (cross s m n : BraidGroup N) * gen (i + n) = gen i * cross s m n := by
  induction m generalizing s with
  | zero => omega
  | succ m ih =>
    rcases Nat.eq_or_lt_of_le hs with rfl | hlt
    · obtain ⟨m, rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
      rw [cross_succ, cross_succ]
      calc cross (s + 1 + 1) m n * row (s + 1) n * row s n * gen (s + n)
          = cross (s + 1 + 1) m n * (row (s + 1) n * row s n * gen (s + n)) := by
            simp only [mul_assoc]
        _ = cross (s + 1 + 1) m n * (gen s * (row (s + 1) n * row s n)) := by
            rw [row_mul_row_mul_gen (by omega)]
        _ = cross (s + 1 + 1) m n * gen s * (row (s + 1) n * row s n) := by
            simp only [mul_assoc]
        _ = gen s * cross (s + 1 + 1) m n * (row (s + 1) n * row s n) := by
            rw [(commute_gen_cross m n (by omega : s + 1 < s + 1 + 1)).eq]
        _ = gen s * (cross (s + 1 + 1) m n * row (s + 1) n * row s n) := by
            simp only [mul_assoc]
    · rw [cross_succ, mul_assoc, (commute_row_gen n (by omega : s + n < i + n)).eq, ← mul_assoc,
        ih (by omega) (by omega) (by omega), mul_assoc]

theorem shift_cross {k : ℕ} (s : ℕ) (h : s + k ≤ N) {t m n : ℕ} (ht : t + m + n ≤ k) :
    shift s h (cross t m n : BraidGroup k) = cross (s + t) m n := by
  induction m generalizing t with
  | zero => rw [cross_zero, cross_zero, map_one]
  | succ m ih =>
    rw [cross_succ, cross_succ, map_mul, ih (by omega), shift_row s h (by omega), Nat.add_assoc]

theorem cast_cross {N' : ℕ} (e : N = N') (s m n : ℕ) :
    cast e (cross s m n : BraidGroup N) = cross s m n := by
  subst e
  rfl

/-! ## The permutations of the crossings -/

theorem toPerm_gen_apply_val {i : ℕ} (h : i + 1 < N) (x : Fin N) :
    (toPerm N (gen i) x).val =
      if x.val = i then i + 1 else if x.val = i + 1 then i else x.val := by
  rw [gen_of_lt h, toPerm_σ, adjSwap, Equiv.swap_apply_def]
  simp only [Fin.ext_iff]
  split_ifs <;> rfl

/-- The permutation of `row s n`: positions `s, …, s + n - 1` move one place to the right, and
position `s + n` moves to `s`. -/
theorem toPerm_row_apply_val {s n : ℕ} (hN : s + n < N) (x : Fin N) :
    (toPerm N (row s n) x).val =
      if x.val < s then x.val else if x.val < s + n then x.val + 1
      else if x.val = s + n then s else x.val := by
  induction n generalizing s x with
  | zero =>
    rw [row_zero, map_one, Equiv.Perm.one_apply]
    split_ifs <;> omega
  | succ n ih =>
    rw [row_succ, map_mul, Equiv.Perm.mul_apply, toPerm_gen_apply_val (by omega),
      ih (by omega : s + 1 + n < N) x]
    split_ifs <;> omega

/-- The permutation of `cross s m n`: the `n` positions from `s` on move `m` places to the right
and the `m` positions after them move `n` places to the left. -/
theorem toPerm_cross_apply_val {s m n : ℕ} (hN : s + m + n ≤ N) (x : Fin N) :
    (toPerm N (cross s m n) x).val =
      if x.val < s then x.val else if x.val < s + n then x.val + m
      else if x.val < s + n + m then x.val - n else x.val := by
  induction m generalizing s x with
  | zero =>
    rw [cross_zero, map_one, Equiv.Perm.one_apply]
    split_ifs <;> omega
  | succ m ih =>
    rw [cross_succ, map_mul, Equiv.Perm.mul_apply, ih (by omega : s + 1 + m + n ≤ N),
      toPerm_row_apply_val (by omega : s + n < N) x]
    split_ifs <;> omega

/-! ## The block crossing on `m + n` strands -/

section crossing

variable {m n p : ℕ}

/-- `JS86-S2-D06` (Joyal–Street 1986, §2, Example 2, p. 7).
The block crossing in `B_{m+n}`: the first `m` strands pass across the last `n`. It is the
source's braiding `c_{m,n} : m + n → n + m` of the braid category, with products read in
diagrammatic order (`cross_eq_prod`, `row_eq_prod`). -/
def crossing (m n : ℕ) : BraidGroup (m + n) :=
  cross 0 m n

@[simp]
theorem crossing_zero_left (n : ℕ) : crossing 0 n = 1 :=
  rfl

@[simp]
theorem crossing_zero_right (m : ℕ) : crossing m 0 = 1 :=
  cross_zero_right 0 m

/-- The block crossing commutes with the renaming of generators along equalities of the two
strand counts. -/
theorem cast_crossing {m' n' : ℕ} (hm : m = m') (hn : n = n') :
    cast (congrArg₂ (· + ·) hm hn) (crossing m n) = crossing m' n' := by
  subst hm hn
  rfl

/-- The crossing of one strand with one strand is the generator of `B_2`. -/
theorem crossing_one_one : crossing 1 1 = σ₀ := by
  rw [crossing, cross_one_left, row_succ, row_zero, mul_one]
  exact gen_of_lt (by decide)

/-- `JS86-S2-R06` (Joyal–Street 1986, §2, Example 2, p. 8).
The braiding of the braid category is not a symmetry: `c_{1,1}` is the generator of `B_2`
(`crossing_one_one`), and its square is not the identity braid. -/
theorem crossing_one_one_mul_self_ne_one : crossing 1 1 * crossing 1 1 ≠ 1 := by
  rw [crossing_one_one]
  exact σ_mul_σ_ne_one _

/-- The permutation of the block crossing: the first `n` positions move `m` places to the right and
the last `m` positions move `n` places to the left. The word `w ∘ toPerm (crossing m n)` reads
the last `n` letters of `w` first and the first `m` letters after them. -/
theorem toPerm_crossing_apply (m n : ℕ) (x : Fin (m + n)) :
    (toPerm (m + n) (crossing m n) x).val = if x.val < n then x.val + m else x.val - n := by
  rw [crossing, toPerm_cross_apply_val (by omega : 0 + m + n ≤ m + n) x]
  split_ifs <;> omega

/-- A property of the generators that is stable under products and inverses passes from the
generators to every braid: if `c * g (σ i) = f (σ i) * c` for all `i`, then
`c * g a = f a * c` for all `a`. -/
theorem semiconjBy_of_σ {k : ℕ} {G : Type*} [Group G] (f g : BraidGroup k →* G) (c : G)
    (h : ∀ i : Fin (k - 1), SemiconjBy c (g (σ i)) (f (σ i))) (a : BraidGroup k) :
    SemiconjBy c (g a) (f a) := by
  induction a using induction_on with
  | one => rw [map_one, map_one]; exact SemiconjBy.one_right c
  | σ i => exact h i
  | mul x y hx hy => rw [map_mul, map_mul]; exact hx.mul_right hy
  | inv x hx => rw [map_inv, map_inv]; exact hx.inv_right

/-- A braid on the first `m` strands, followed by the block crossing, is the block crossing
followed by the same braid on the last `m` strands. -/
theorem shift_mul_crossing_left (a : BraidGroup m) :
    shift 0 (by omega) a * crossing m n = crossing m n * shift n (by omega) a := by
  refine (semiconjBy_of_σ (shift 0 (by omega)) (shift n (by omega)) (crossing m n)
    (fun i ↦ ?_) a).eq.symm
  rw [shift_σ, shift_σ, σ_eq_gen, σ_eq_gen]
  change cross 0 m n * gen (n + i.val) = gen (0 + i.val) * cross 0 m n
  rw [Nat.zero_add, Nat.add_comm n i.val]
  exact cross_mul_gen_left (by omega) (Nat.zero_le _) (by omega)

/-- A braid on the last `n` strands, followed by the block crossing, is the block crossing
followed by the same braid on the first `n` strands. -/
theorem shift_mul_crossing_right (b : BraidGroup n) :
    shift m le_rfl b * crossing m n = crossing m n * shift 0 (by omega) b := by
  refine (semiconjBy_of_σ (shift m le_rfl) (shift 0 (by omega)) (crossing m n)
    (fun j ↦ ?_) b).eq.symm
  rw [shift_σ, shift_σ, σ_eq_gen, σ_eq_gen]
  change cross 0 m n * gen (0 + j.val) = gen (m + j.val) * cross 0 m n
  rw [Nat.zero_add, Nat.add_comm m j.val]
  exact cross_mul_gen_right (by omega) (Nat.zero_le _) (by omega)

/-- `JS86-S2-R03` (Joyal–Street 1986, §2, Example 2, p. 7).
The block crossing is natural for juxtaposition: `a ⊕ b` followed by the crossing is the crossing
followed by `b ⊕ a`, up to the renaming of generators between `n + m` and `m + n` strands. -/
theorem crossing_naturality (a : BraidGroup m) (b : BraidGroup n) :
    juxt a b * crossing m n = crossing m n * cast (Nat.add_comm n m) (juxt b a) := by
  have hc : Commute (shift 0 (by omega : 0 + n ≤ m + n) b)
      (shift n (by omega : n + m ≤ m + n) a) :=
    commute_shift_shift 0 _ n _ (by omega) b a
  rw [juxt_eq, juxt_eq, map_mul, cast_shift, cast_shift, mul_assoc, shift_mul_crossing_right,
    ← mul_assoc, shift_mul_crossing_left, mul_assoc, hc.eq]

/-- `JS86-S2-R04` (Joyal–Street 1986, §2, Example 2, p. 8; axiom B1 of §1, p. 2).
The first hexagon equation: the crossing of `m` strands with `n + p` strands is the crossing
with the first `n`, juxtaposed with `p` straight strands, followed by `n` straight strands
juxtaposed with the crossing with the last `p`. -/
theorem crossing_add_right (m n p : ℕ) :
    crossing m (n + p) =
      cast (Nat.add_assoc m n p) (juxt (crossing m n) (1 : BraidGroup p)) *
        cast (by omega : n + (m + p) = m + (n + p)) (juxt (1 : BraidGroup n) (crossing m p)) := by
  rw [juxt_one_right, juxt_one_left, cast_shift, cast_shift, crossing, crossing, crossing,
    shift_cross 0 _ (by omega), shift_cross n _ (by omega), cross_add_right]
  simp only [Nat.zero_add, Nat.add_zero]

/-- `JS86-S2-R05` (Joyal–Street 1986, §2, Example 2, p. 8; axiom B2 of §1, p. 2).
The second hexagon equation: the crossing of `m + n` strands with `p` strands is `m` straight
strands juxtaposed with the crossing of `n` with `p`, followed by the crossing of `m` with `p`
juxtaposed with `n` straight strands. -/
theorem crossing_add_left (m n p : ℕ) :
    crossing (m + n) p =
      cast (Nat.add_assoc m n p).symm (juxt (1 : BraidGroup m) (crossing n p)) *
        cast (by omega : m + p + n = m + n + p) (juxt (crossing m p) (1 : BraidGroup n)) := by
  rw [juxt_one_right, juxt_one_left, cast_shift, cast_shift, crossing, crossing, crossing,
    shift_cross m _ (by omega), shift_cross 0 _ (by omega), cross_add_left]
  simp only [Nat.zero_add, Nat.add_zero]

end crossing

end BraidGroup

/-! ## Axiom audit -/

/-- info: 'ProjectEpisteme.BraidGroup.crossing_naturality' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms BraidGroup.crossing_naturality

/-- info: 'ProjectEpisteme.BraidGroup.crossing_add_right' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms BraidGroup.crossing_add_right

/-- info: 'ProjectEpisteme.BraidGroup.crossing_add_left' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms BraidGroup.crossing_add_left

/-- info: 'ProjectEpisteme.BraidGroup.toPerm_crossing_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms BraidGroup.toPerm_crossing_apply

end ProjectEpisteme
