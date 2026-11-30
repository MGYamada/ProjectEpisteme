/-
Copyright (c) 2026 Masahiko G. Yamada. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
public import Mathlib.Analysis.Convex.Contractible
public import Mathlib.Analysis.Convex.PathConnected
public import Mathlib.Topology.MetricSpace.Pseudo.Lemmas

/-!
# alg-d, Chapter 0: 例: 基本亜群 — the subdivision argument for 定理 10 and 定理 11

Source: alg-d, 「全ての概念はKan拡張である」, Chapter 0, `fundamental_groupoid.pdf`
(<https://alg-d.com/math/kan_extension/fundamental_groupoid.pdf>), printed date 2026-05-12,
SHA-256 `2fd1421bdf84953a398ef37d1ed5c42bc52f0fafa57465b26b06851ed3699acc`,
retrieved 2026-11-26. Ledger: `docs/ledger/algd/C0-FUNDGPD.md`.

The source states 定理 10 (the Seifert–van Kampen theorem for fundamental groupoids, p.4) and
定理 11 (for fundamental groups, pp.4–5) without proof. This module does not prove them, and
their ledger rows stay `blocked`. It holds the topological part of a proof, R. Brown's subdivision
argument (<https://groupoids.org.uk/pdffiles/vKT-proof.pdf>), for the path classes between
arbitrary points. No declaration of this module carries a source ID, and the module imports
mathlib only.

## Contents

Let `X = U ∪ V` with `U` and `V` open, and let `M` be a semigroup.

* `VKData U V M` is a pair of maps from the path classes of `U` and of `V` to `M` that send
  concatenation to multiplication and agree on the path classes of `U ∩ V`.
* `VKData.ext` extends such a pair to the path classes of `X`. It is multiplicative
  (`VKData.ext_trans`) and restricts to the given maps (`VKData.ext_map_left`,
  `VKData.ext_map_right`).
* `quotient_induction`: a property of path classes of `X` that holds for the images of the path
  classes of `U` and of `V` and is closed under concatenation holds for every path class. It
  gives the uniqueness of a multiplicative extension.

## Method

A path `γ` is extended to `ℝ`. A subinterval is small when `γ` maps it into `U` or into `V`; the
value of a small interval `[a, b]` is the value of the given data on the restricted path
(`VKData.loc`). By the Lebesgue number lemma a uniform subdivision into small intervals exists
(`exists_smallPart`), and the value of `γ` is the product of the values of its pieces (`chain`,
`VKData.lineVal`). A convex set that is mapped into `U` or into `V` is simply connected, so the
values of the segments in it compose (`VKData.loc_mul_loc`). This gives the independence of the
subdivision (`VKData.chain_refine`), and, applied to the small squares of a subdivided homotopy
(`exists_smallGrid`), the invariance under homotopy (`VKData.lineVal_eq_of_homotopy`).

Values in a semigroup, instead of morphisms of a category, keep every equation free of
transports along equalities of objects.

## What 定理 10 and 定理 11 still need

* The functors `π₁(U ∩ V, A) ⥤ π₁(U, A)`, … induced by the inclusions, and their commutative
  square.
* For functors into a category `G` that agree on `U ∩ V`: the `VKData` they define, with `M` the
  arrows of `G` and a zero adjoined; the functor that `VKData.ext` defines; its uniqueness from
  `quotient_induction`.
* The reduction of a set `A` of basepoints that meets every path component of `U`, of `V` and of
  `U ∩ V` to the case of all points, by conjugating with chosen paths to `A`.
* The pushout statements in `GPD` and in `GrpCat`.
-/

@[expose] public section

namespace ProjectEpisteme.AlgD.FundGpd

open unitInterval Set

variable {X : Type*} [TopologicalSpace X]

/-! ## Paths in a subspace -/

/-- A path of `X` that stays in `S`, as a path of the subspace `S`. -/
def pathIn {S : Set X} {x y : X} (p : Path x y) (h : ∀ t, p t ∈ S) :
    Path (⟨x, p.source ▸ h 0⟩ : S) ⟨y, p.target ▸ h 1⟩ where
  toFun t := ⟨p t, h t⟩
  continuous_toFun := p.continuous.subtype_mk h
  source' := Subtype.ext p.source
  target' := Subtype.ext p.target

theorem trans_mem {S : Set X} {x y z : X} {p : Path x y} {q : Path y z} (hp : ∀ t, p t ∈ S)
    (hq : ∀ t, q t ∈ S) (t : I) : (p.trans q) t ∈ S := by
  have h : (p.trans q) t ∈ range (p.trans q) := mem_range_self t
  rw [Path.trans_range] at h
  rcases h with ⟨s, hs⟩ | ⟨s, hs⟩
  · exact hs ▸ hp s
  · exact hs ▸ hq s

theorem pathIn_trans {S : Set X} {x y z : X} (p : Path x y) (q : Path y z) (hp : ∀ t, p t ∈ S)
    (hq : ∀ t, q t ∈ S) :
    pathIn (p.trans q) (trans_mem hp hq) = (pathIn p hp).trans (pathIn q hq) := by
  ext t
  change (p.trans q) t = (((pathIn p hp).trans (pathIn q hq)) t : X)
  rw [Path.trans_apply, Path.trans_apply]
  split_ifs <;> rfl

/-! ## Local data on a cover by two sets -/

/-- Maps from the path classes of `U` and of `V` to a semigroup `M` that send concatenation to
multiplication and agree on the path classes of `U ∩ V`. -/
structure VKData (U V : Set X) (M : Type*) [Mul M] where
  /-- The value of a path class of `U`. -/
  onU : ∀ {x y : U}, Path.Homotopic.Quotient x y → M
  /-- The value of a path class of `V`. -/
  onV : ∀ {x y : V}, Path.Homotopic.Quotient x y → M
  onU_trans : ∀ {x y z : U} (P : Path.Homotopic.Quotient x y) (Q : Path.Homotopic.Quotient y z),
    onU (P.trans Q) = onU P * onU Q
  onV_trans : ∀ {x y z : V} (P : Path.Homotopic.Quotient x y) (Q : Path.Homotopic.Quotient y z),
    onV (P.trans Q) = onV P * onV Q
  compat : ∀ {x y : ↥(U ∩ V)} (P : Path.Homotopic.Quotient x y),
    onU (P.map (ContinuousMap.inclusion inter_subset_left)) =
      onV (P.map (ContinuousMap.inclusion inter_subset_right))

/-- `g` maps `S` into `U` or into `V`. -/
def SmallOn (U V : Set X) {E : Type*} (g : E → X) (S : Set E) : Prop :=
  (∀ z ∈ S, g z ∈ U) ∨ ∀ z ∈ S, g z ∈ V

omit [TopologicalSpace X] in
theorem SmallOn.mono {U V : Set X} {E : Type*} {g : E → X} {S T : Set E} (h : SmallOn U V g S)
    (hT : T ⊆ S) : SmallOn U V g T :=
  h.imp (fun h z hz ↦ h z (hT hz)) fun h z hz ↦ h z (hT hz)

namespace VKData

variable {U V : Set X} {M : Type*} [Semigroup M] [Inhabited M] (D : VKData U V M)

open Classical in
/-- The value of a path of `X` that stays in `U` or in `V`; a default value otherwise. -/
noncomputable def val {x y : X} (p : Path x y) : M :=
  if h : ∀ t, p t ∈ U then D.onU (.mk (pathIn p h))
  else if h : ∀ t, p t ∈ V then D.onV (.mk (pathIn p h)) else default

theorem val_of_left {x y : X} (p : Path x y) (h : ∀ t, p t ∈ U) :
    D.val p = D.onU (.mk (pathIn p h)) :=
  dite_eq_left h

theorem val_of_right {x y : X} (p : Path x y) (h : ∀ t, p t ∈ V) :
    D.val p = D.onV (.mk (pathIn p h)) := by
  by_cases hU : ∀ t, p t ∈ U
  · rw [D.val_of_left p hU]
    exact D.compat (.mk (pathIn p fun t ↦ (⟨hU t, h t⟩ : p t ∈ U ∩ V)))
  · rw [val, dite_eq_right hU, dite_eq_left h]

theorem val_congr {x y x' y' : X} (p : Path x y) (q : Path x' y') (h : ∀ t, p t = q t) :
    D.val p = D.val q := by
  obtain rfl : x = x' := by rw [← p.source, ← q.source, h]
  obtain rfl : y = y' := by rw [← p.target, ← q.target, h]
  obtain rfl : p = q := Path.ext (funext h)
  rfl

theorem val_trans {x y z : X} (p : Path x y) (q : Path y z)
    (h : ((∀ t, p t ∈ U) ∧ ∀ t, q t ∈ U) ∨ ((∀ t, p t ∈ V) ∧ ∀ t, q t ∈ V)) :
    D.val (p.trans q) = D.val p * D.val q := by
  rcases h with ⟨hp, hq⟩ | ⟨hp, hq⟩
  · rw [D.val_of_left _ (trans_mem hp hq), D.val_of_left p hp, D.val_of_left q hq,
      pathIn_trans p q hp hq, ← D.onU_trans]
    rfl
  · rw [D.val_of_right _ (trans_mem hp hq), D.val_of_right p hp, D.val_of_right q hq,
      pathIn_trans p q hp hq, ← D.onV_trans]
    rfl

/-! ## Segments in a convex set -/

variable {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E] [ContinuousAdd E]
  [ContinuousSMul ℝ E]

theorem _root_.ProjectEpisteme.AlgD.FundGpd.homotopic_map_of_convex {Y : Type*}
    [TopologicalSpace Y] {S : Set E} (hS : Convex ℝ S) (f : C(S, Y)) {a b : S} (p q : Path a b) :
    (p.map f.continuous).Homotopic (q.map f.continuous) := by
  have := hS.contractibleSpace ⟨a, a.2⟩
  exact (SimplyConnectedSpace.paths_homotopic p q).map f

theorem _root_.ProjectEpisteme.AlgD.FundGpd.segment_mem {S : Set E} (hS : Convex ℝ S) {a b : E}
    (ha : a ∈ S) (hb : b ∈ S) (t : I) : Path.segment a b t ∈ S :=
  hS.segment_subset ha hb (by rw [← Path.range_segment]; exact mem_range_self t)

/-- Two paths with the same endpoints in a convex set that is mapped into `U` or into `V` have
the same value. -/
theorem val_map_eq_of_convex (g : C(E, X)) {S : Set E} (hS : Convex ℝ S) (hg : SmallOn U V g S)
    {a b : E} (p q : Path a b) (hp : ∀ t, p t ∈ S) (hq : ∀ t, q t ∈ S) :
    D.val (p.map g.continuous) = D.val (q.map g.continuous) := by
  rcases hg with hg | hg
  · rw [D.val_of_left _ fun t ↦ hg _ (hp t), D.val_of_left _ fun t ↦ hg _ (hq t)]
    exact congrArg D.onU (Quotient.sound (homotopic_map_of_convex hS
      ⟨fun z ↦ (⟨g z, hg z z.2⟩ : U), g.continuous.comp continuous_subtype_val |>.subtype_mk _⟩
      (pathIn p hp) (pathIn q hq)))
  · rw [D.val_of_right _ fun t ↦ hg _ (hp t), D.val_of_right _ fun t ↦ hg _ (hq t)]
    exact congrArg D.onV (Quotient.sound (homotopic_map_of_convex hS
      ⟨fun z ↦ (⟨g z, hg z z.2⟩ : V), g.continuous.comp continuous_subtype_val |>.subtype_mk _⟩
      (pathIn p hp) (pathIn q hq)))

/-- The value of the segment from `a` to `b`, mapped to `X` by `g`. -/
noncomputable def loc (g : C(E, X)) (a b : E) : M :=
  D.val ((Path.segment a b).map g.continuous)

theorem loc_congr {E' : Type*} [AddCommGroup E'] [Module ℝ E'] [TopologicalSpace E']
    [ContinuousAdd E'] [ContinuousSMul ℝ E'] (g : C(E, X)) (g' : C(E', X)) {a b : E} {a' b' : E'}
    (h : ∀ t : I, g (AffineMap.lineMap a b (t : ℝ)) = g' (AffineMap.lineMap a' b' (t : ℝ))) :
    D.loc g a b = D.loc g' a' b' :=
  D.val_congr _ _ h

/-- In a convex set that is mapped into `U` or into `V`, the values of segments compose. -/
theorem loc_mul_loc (g : C(E, X)) {S : Set E} (hS : Convex ℝ S) (hg : SmallOn U V g S) {a b c : E}
    (ha : a ∈ S) (hb : b ∈ S) (hc : c ∈ S) : D.loc g a b * D.loc g b c = D.loc g a c := by
  have hab := segment_mem hS ha hb
  have hbc := segment_mem hS hb hc
  rw [loc, loc, ← D.val_trans, ← Path.map_trans]
  · exact D.val_map_eq_of_convex g hS hg _ _ (trans_mem hab hbc) (segment_mem hS ha hc)
  · exact hg.imp (fun h ↦ ⟨fun t ↦ h _ (hab t), fun t ↦ h _ (hbc t)⟩)
      fun h ↦ ⟨fun t ↦ h _ (hab t), fun t ↦ h _ (hbc t)⟩

end VKData

/-! ## Products along a sequence of points -/

section Chain

variable {M : Type*} [Semigroup M] {T T' : Type*}

/-- The product `L (t 0) (t 0) * L (t 0) (t 1) * ⋯ * L (t (n - 1)) (t n)`. -/
def chain (L : T → T → M) (t : ℕ → T) : ℕ → M
  | 0 => L (t 0) (t 0)
  | n + 1 => chain L t n * L (t n) (t (n + 1))

theorem chain_congr {L : T → T → M} {L' : T' → T' → M} {t : ℕ → T} {t' : ℕ → T'} {n : ℕ}
    (h0 : L (t 0) (t 0) = L' (t' 0) (t' 0))
    (h : ∀ k < n, L (t k) (t (k + 1)) = L' (t' k) (t' (k + 1))) :
    chain L t n = chain L' t' n := by
  induction n with
  | zero => exact h0
  | succ n ih => rw [chain, chain, ih fun k hk ↦ h k (by omega), h n (by omega)]

theorem chain_mul_self {L : T → T → M} {t : ℕ → T} {n : ℕ}
    (h0 : L (t 0) (t 0) * L (t 0) (t 0) = L (t 0) (t 0))
    (h : ∀ k < n, L (t k) (t (k + 1)) * L (t (k + 1)) (t (k + 1)) = L (t k) (t (k + 1))) :
    chain L t n * L (t n) (t n) = chain L t n := by
  cases n with
  | zero => exact h0
  | succ n => rw [chain, mul_assoc, h n (by omega)]

theorem self_mul_chain {L : T → T → M} {t : ℕ → T} (n : ℕ)
    (h0 : L (t 0) (t 0) * L (t 0) (t 0) = L (t 0) (t 0)) :
    L (t 0) (t 0) * chain L t n = chain L t n := by
  induction n with
  | zero => exact h0
  | succ n ih => rw [chain, ← mul_assoc, ih]

/-- If the values compose on `S`, a stretch of the sequence inside `S` contributes one factor. -/
theorem chain_add_of_mem {L : T → T → M} {t : ℕ → T} {S : Set T}
    (hL : ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, L a b * L b c = L a c) (n j : ℕ)
    (hmem : ∀ k ≤ j, t (n + k) ∈ S) (h0 : chain L t n * L (t n) (t n) = chain L t n) :
    chain L t (n + j) = chain L t n * L (t n) (t (n + j)) := by
  induction j with
  | zero => exact h0.symm
  | succ j ih =>
    have h1 : t n ∈ S := hmem 0 (by omega)
    have h2 : t (n + j + 1) ∈ S := hmem (j + 1) le_rfl
    rw [← Nat.add_assoc, chain, ih fun k hk ↦ hmem k (by omega), mul_assoc,
      hL _ h1 _ (hmem j (by omega)) _ h2]

theorem chain_add {L : T → T → M} {L' : T' → T' → M} {t : ℕ → T} {t' : ℕ → T'} (n j : ℕ)
    (h0 : chain L t n * L' (t' 0) (t' 0) = chain L t n)
    (h : ∀ k < j, L (t (n + k)) (t (n + k + 1)) = L' (t' k) (t' (k + 1))) :
    chain L t (n + j) = chain L t n * chain L' t' j := by
  induction j with
  | zero => exact h0.symm
  | succ j ih =>
    rw [← Nat.add_assoc, chain, chain, ih fun k hk ↦ h k (by omega), h j (by omega), mul_assoc]

/-- Two sequences joined by rungs: if every square commutes, so does the ladder. -/
theorem chain_square {L : T → T → M} {t t' : ℕ → T} {n : ℕ}
    (h0 : L (t 0) (t 0) * L (t 0) (t' 0) = L (t 0) (t' 0) * L (t' 0) (t' 0))
    (h : ∀ k < n, L (t k) (t (k + 1)) * L (t (k + 1)) (t' (k + 1)) =
      L (t k) (t' k) * L (t' k) (t' (k + 1))) :
    chain L t n * L (t n) (t' n) = L (t 0) (t' 0) * chain L t' n := by
  induction n with
  | zero => exact h0
  | succ n ih =>
    rw [chain, chain, mul_assoc, h n (by omega), ← mul_assoc, ih fun k hk ↦ h k (by omega),
      mul_assoc]

end Chain

/-! ## Uniform subdivisions of the line -/

/-- The `k`-th point of the uniform subdivision with step `1 / N`. -/
noncomputable def unif (N k : ℕ) : ℝ :=
  k / N

theorem unif_zero (N : ℕ) : unif N 0 = 0 := by
  simp [unif]

theorem unif_self {N : ℕ} (hN : 0 < N) : unif N N = 1 := by
  have : (N : ℝ) ≠ 0 := by positivity
  simp [unif, this]

theorem unif_le (N k : ℕ) : unif N k ≤ unif N (k + 1) := by
  unfold unif
  gcongr
  simp

theorem unif_mul {N m : ℕ} (hm : 0 < m) (n : ℕ) : unif (N * m) (n * m) = unif N n := by
  have : (m : ℝ) ≠ 0 := by positivity
  unfold unif
  push_cast
  rw [mul_div_mul_right _ _ this]

theorem unif_mul_add_mem {N m : ℕ} (hN : 0 < N) (hm : 0 < m) (n : ℕ) {k : ℕ} (hk : k ≤ m) :
    unif (N * m) (n * m + k) ∈ Icc (unif N n) (unif N (n + 1)) := by
  have hN' : (0 : ℝ) < N := by positivity
  have hm' : (0 : ℝ) < m := by positivity
  have hk' : (k : ℝ) ≤ m := by exact_mod_cast hk
  have hk0 : (0 : ℝ) ≤ k := by positivity
  unfold unif
  push_cast
  constructor
  · rw [div_le_div_iff₀ hN' (by positivity)]
    nlinarith [mul_nonneg hk0 hN'.le]
  · rw [div_le_div_iff₀ (by positivity) hN']
    nlinarith [mul_le_mul_of_nonneg_right hk' hN'.le]

theorem unif_mem_unit {N k : ℕ} (hN : 0 < N) (hk : k ≤ N) : unif N k ∈ Icc (0 : ℝ) 1 := by
  have hN' : (0 : ℝ) < N := by positivity
  have hk' : (k : ℝ) ≤ N := by exact_mod_cast hk
  unfold unif
  exact ⟨by positivity, (div_le_one hN').2 hk'⟩

theorem dist_unif_lt {N : ℕ} {δ : ℝ} (hδ : 1 / (N : ℝ) < δ) {k : ℕ} {z : ℝ}
    (hz : z ∈ Icc (unif N k) (unif N (k + 1))) : dist z (unif N k) < δ := by
  have h : unif N (k + 1) = unif N k + 1 / N := by
    unfold unif
    push_cast
    ring
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith [hz.1, hz.2]

/-- Every interval of the uniform subdivision with step `1 / N` is mapped into `U` or into `V`. -/
def SmallPart (U V : Set X) (g : ℝ → X) (N : ℕ) : Prop :=
  ∀ k < N, SmallOn U V g (Icc (unif N k) (unif N (k + 1)))

/-- By the Lebesgue number lemma, every fine enough uniform subdivision of `[0, 1]` consists of
intervals mapped into `U` or into `V`. -/
theorem exists_smallPart {U V : Set X} (hU : IsOpen U) (hV : IsOpen V) (hUV : U ∪ V = univ)
    (g : C(ℝ, X)) : ∃ N₀, 0 < N₀ ∧ ∀ N, N₀ ≤ N → SmallPart U V g N := by
  obtain ⟨δ, hδ, h⟩ := lebesgue_number_lemma_of_metric (s := Icc (0 : ℝ) 1)
    (c := fun b : Bool ↦ cond b (g ⁻¹' U) (g ⁻¹' V)) isCompact_Icc
    (fun b ↦ by cases b <;> [exact hV.preimage g.continuous; exact hU.preimage g.continuous])
    (fun z _ ↦ by
      have hz : g z ∈ U ∪ V := hUV ▸ mem_univ _
      rcases hz with hz | hz
      · exact mem_iUnion.2 ⟨true, hz⟩
      · exact mem_iUnion.2 ⟨false, hz⟩)
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt hδ
  refine ⟨n + 1, Nat.succ_pos n, fun N hN k hk ↦ ?_⟩
  have hN' : (n : ℝ) + 1 ≤ N := by exact_mod_cast hN
  have hδ' : 1 / (N : ℝ) < δ := lt_of_le_of_lt (by gcongr) hn
  obtain ⟨b, hb⟩ := h (unif N k) (unif_mem_unit (by omega) hk.le)
  cases b
  · exact Or.inr fun z hz ↦ hb (Metric.mem_ball.2 (dist_unif_lt hδ' hz))
  · exact Or.inl fun z hz ↦ hb (Metric.mem_ball.2 (dist_unif_lt hδ' hz))

/-- The two-dimensional version: a fine enough uniform grid on `[0, 1]²` consists of squares
mapped into `U` or into `V`. -/
theorem exists_smallGrid {U V : Set X} (hU : IsOpen U) (hV : IsOpen V) (hUV : U ∪ V = univ)
    (g : C(ℝ × ℝ, X)) : ∃ N, 0 < N ∧ ∀ i < N, ∀ j < N,
      SmallOn U V g (Icc (unif N i) (unif N (i + 1)) ×ˢ Icc (unif N j) (unif N (j + 1))) := by
  obtain ⟨δ, hδ, h⟩ := lebesgue_number_lemma_of_metric (s := Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1)
    (c := fun b : Bool ↦ cond b (g ⁻¹' U) (g ⁻¹' V)) (isCompact_Icc.prod isCompact_Icc)
    (fun b ↦ by cases b <;> [exact hV.preimage g.continuous; exact hU.preimage g.continuous])
    (fun z _ ↦ by
      have hz : g z ∈ U ∪ V := hUV ▸ mem_univ _
      rcases hz with hz | hz
      · exact mem_iUnion.2 ⟨true, hz⟩
      · exact mem_iUnion.2 ⟨false, hz⟩)
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt hδ
  refine ⟨n + 1, Nat.succ_pos n, fun i hi j hj ↦ ?_⟩
  have hδ' : 1 / ((n + 1 : ℕ) : ℝ) < δ := by simpa using hn
  obtain ⟨b, hb⟩ := h (unif (n + 1) i, unif (n + 1) j)
    ⟨unif_mem_unit (Nat.succ_pos n) hi.le, unif_mem_unit (Nat.succ_pos n) hj.le⟩
  have hsub : ∀ z ∈ Icc (unif (n + 1) i) (unif (n + 1) (i + 1)) ×ˢ
      Icc (unif (n + 1) j) (unif (n + 1) (j + 1)),
      z ∈ Metric.ball (unif (n + 1) i, unif (n + 1) j) δ := fun z hz ↦ by
    rw [Metric.mem_ball, Prod.dist_eq]
    exact max_lt (dist_unif_lt hδ' hz.1) (dist_unif_lt hδ' hz.2)
  cases b
  · exact Or.inr fun z hz ↦ hb (hsub z hz)
  · exact Or.inl fun z hz ↦ hb (hsub z hz)

namespace VKData

variable {U V : Set X} {M : Type*} [Semigroup M] [Inhabited M] (D : VKData U V M)

theorem loc_mul_loc_unif (g : C(ℝ, X)) {N : ℕ} (hs : SmallPart U V g N) {k : ℕ} (hk : k < N)
    {a b c : ℝ} (ha : a ∈ Icc (unif N k) (unif N (k + 1)))
    (hb : b ∈ Icc (unif N k) (unif N (k + 1))) (hc : c ∈ Icc (unif N k) (unif N (k + 1))) :
    D.loc g a b * D.loc g b c = D.loc g a c :=
  D.loc_mul_loc g (convex_Icc _ _) (hs k hk) ha hb hc

theorem chain_unif_mul_self (g : C(ℝ, X)) {N : ℕ} (hN : 0 < N) (hs : SmallPart U V g N) {n : ℕ}
    (hn : n ≤ N) :
    chain (D.loc g) (unif N) n * D.loc g (unif N n) (unif N n) = chain (D.loc g) (unif N) n :=
  chain_mul_self
    (D.loc_mul_loc_unif g hs hN (left_mem_Icc.2 (unif_le N 0)) (left_mem_Icc.2 (unif_le N 0))
      (left_mem_Icc.2 (unif_le N 0)))
    fun k hk ↦ D.loc_mul_loc_unif g hs (by omega) (left_mem_Icc.2 (unif_le N k))
      (right_mem_Icc.2 (unif_le N k)) (right_mem_Icc.2 (unif_le N k))

/-- Refining a uniform subdivision into small intervals does not change the product. -/
theorem chain_refine (g : C(ℝ, X)) {N : ℕ} (hN : 0 < N) {m : ℕ} (hm : 0 < m)
    (hs : SmallPart U V g N) :
    chain (D.loc g) (unif (N * m)) (N * m) = chain (D.loc g) (unif N) N := by
  have key : ∀ n ≤ N, chain (D.loc g) (unif (N * m)) (n * m) = chain (D.loc g) (unif N) n := by
    intro n
    induction n with
    | zero =>
      intro _
      rw [Nat.zero_mul, chain, chain, unif_zero, unif_zero]
    | succ n ih =>
      intro hn
      have hmem : ∀ k ≤ m, unif (N * m) (n * m + k) ∈ Icc (unif N n) (unif N (n + 1)) :=
        fun k hk ↦ unif_mul_add_mem hN hm n hk
      rw [Nat.succ_mul, chain_add_of_mem (L := D.loc g) (t := unif (N * m))
        (S := Icc (unif N n) (unif N (n + 1)))
        (fun a ha b hb c hc ↦ D.loc_mul_loc_unif g hs (k := n) (by omega) ha hb hc) (n * m) m hmem,
        ih (by omega), unif_mul hm, ← Nat.succ_mul, unif_mul hm, chain]
      rw [ih (by omega), unif_mul hm]
      exact D.chain_unif_mul_self g hN hs (by omega)
  exact key N le_rfl

open Classical in
/-- The value of a map from the line: the product over a uniform subdivision into small
intervals, if there is one. -/
noncomputable def lineVal (g : C(ℝ, X)) : M :=
  if h : ∃ N, 0 < N ∧ SmallPart U V g N then chain (D.loc g) (unif h.choose) h.choose
  else default

theorem lineVal_eq (g : C(ℝ, X)) {N : ℕ} (hN : 0 < N) (hs : SmallPart U V g N) :
    D.lineVal g = chain (D.loc g) (unif N) N := by
  have h : ∃ N, 0 < N ∧ SmallPart U V g N := ⟨N, hN, hs⟩
  obtain ⟨hN', hs'⟩ := h.choose_spec
  rw [lineVal, dite_eq_left h, ← D.chain_refine g hN' hN hs', ← D.chain_refine g hN hN' hs,
    Nat.mul_comm]

/-! ## Invariance under homotopy -/

/-- The restriction of a map from the plane to the horizontal line at height `s`. -/
def _root_.ProjectEpisteme.AlgD.FundGpd.rowMap (g : C(ℝ × ℝ, X)) (s : ℝ) : C(ℝ, X) :=
  g.comp ⟨fun t ↦ (s, t), by fun_prop⟩

omit [TopologicalSpace X] [Semigroup M] [Inhabited M] in
theorem _root_.ProjectEpisteme.AlgD.FundGpd.lineMap_row (s a b t : ℝ) :
    AffineMap.lineMap ((s, a) : ℝ × ℝ) (s, b) t = (s, AffineMap.lineMap a b t) :=
  Prod.ext (by simp [AffineMap.fst_lineMap]) (by simp [AffineMap.snd_lineMap])

/-- A map from the plane that is constant on `t ≤ 0` and on `1 ≤ t` has the same value on the
lines `s = 0` and `s = 1`. -/
theorem lineVal_rowMap_eq (hU : IsOpen U) (hV : IsOpen V) (hUV : U ∪ V = univ) (g : C(ℝ × ℝ, X))
    {x y : X} (hx : ∀ z : ℝ × ℝ, z.2 ≤ 0 → g z = x) (hy : ∀ z : ℝ × ℝ, 1 ≤ z.2 → g z = y) :
    D.lineVal (rowMap g 0) = D.lineVal (rowMap g 1) := by
  obtain ⟨N, hN, hgrid⟩ := exists_smallGrid hU hV hUV g
  -- the value of a row inside a strip is the product along the row in the plane
  have hA : ∀ i < N, ∀ s ∈ Icc (unif N i) (unif N (i + 1)),
      D.lineVal (rowMap g s) = chain (D.loc g) (fun k ↦ (s, unif N k)) N := by
    intro i hi s hs
    have hsm : SmallPart U V (rowMap g s) N := fun k hk ↦
      (hgrid i hi k hk).imp (fun h z hz ↦ h (s, z) ⟨hs, hz⟩) fun h z hz ↦ h (s, z) ⟨hs, hz⟩
    rw [D.lineVal_eq _ hN hsm]
    exact chain_congr (D.loc_congr _ _ fun t ↦ congrArg g (lineMap_row s _ _ t).symm)
      fun k _ ↦ D.loc_congr _ _ fun t ↦ congrArg g (lineMap_row s _ _ t).symm
  -- two rows in the same strip have the same product
  have hB : ∀ i < N, ∀ s ∈ Icc (unif N i) (unif N (i + 1)),
      ∀ s' ∈ Icc (unif N i) (unif N (i + 1)),
      chain (D.loc g) (fun k ↦ (s, unif N k)) N = chain (D.loc g) (fun k ↦ (s', unif N k)) N := by
    intro i hi s hs s' hs'
    have hQ : ∀ k < N, ∀ a ∈ Icc (unif N i) (unif N (i + 1)) ×ˢ Icc (unif N k) (unif N (k + 1)),
        ∀ b ∈ Icc (unif N i) (unif N (i + 1)) ×ˢ Icc (unif N k) (unif N (k + 1)),
        ∀ c ∈ Icc (unif N i) (unif N (i + 1)) ×ˢ Icc (unif N k) (unif N (k + 1)),
        D.loc g a b * D.loc g b c = D.loc g a c := fun k hk a ha b hb c hc ↦
      D.loc_mul_loc g ((convex_Icc _ _).prod (convex_Icc _ _)) (hgrid i hi k hk) ha hb hc
    have hl : ∀ (k : ℕ) {r : ℝ}, r ∈ Icc (unif N i) (unif N (i + 1)) →
        ((r, unif N k) : ℝ × ℝ) ∈
          Icc (unif N i) (unif N (i + 1)) ×ˢ Icc (unif N k) (unif N (k + 1)) :=
      fun k _ hr ↦ ⟨hr, left_mem_Icc.2 (unif_le N k)⟩
    have hr : ∀ (k : ℕ) {r : ℝ}, r ∈ Icc (unif N i) (unif N (i + 1)) →
        ((r, unif N (k + 1)) : ℝ × ℝ) ∈
          Icc (unif N i) (unif N (i + 1)) ×ˢ Icc (unif N k) (unif N (k + 1)) :=
      fun k _ hr ↦ ⟨hr, right_mem_Icc.2 (unif_le N k)⟩
    have hsq := chain_square (L := D.loc g) (t := fun k ↦ (s, unif N k))
      (t' := fun k ↦ (s', unif N k)) (n := N)
      ((hQ 0 hN _ (hl 0 hs) _ (hl 0 hs) _ (hl 0 hs')).trans
        (hQ 0 hN _ (hl 0 hs) _ (hl 0 hs') _ (hl 0 hs')).symm)
      fun k hk ↦ (hQ k hk _ (hl k hs) _ (hr k hs) _ (hr k hs')).trans
        (hQ k hk _ (hl k hs) _ (hl k hs') _ (hr k hs')).symm
    have e1 : D.loc g (s, unif N N) (s', unif N N) = D.loc g (s, unif N N) (s, unif N N) :=
      D.loc_congr _ _ fun t ↦ by
        rw [hy _ (by simp [AffineMap.snd_lineMap, unif_self hN]),
          hy _ (by simp [unif_self hN])]
    have e2 : D.loc g (s, unif N 0) (s', unif N 0) = D.loc g (s', unif N 0) (s', unif N 0) :=
      D.loc_congr _ _ fun t ↦ by
        rw [hx _ (by simp [AffineMap.snd_lineMap, unif_zero]),
          hx _ (by simp [unif_zero])]
    rw [e1, e2, chain_mul_self (L := D.loc g) (t := fun k ↦ (s, unif N k))
      (hQ 0 hN _ (hl 0 hs) _ (hl 0 hs) _ (hl 0 hs))
      fun k hk ↦ hQ k hk _ (hl k hs) _ (hr k hs) _ (hr k hs),
      self_mul_chain (L := D.loc g) (t := fun k ↦ (s', unif N k)) N
        (hQ 0 hN _ (hl 0 hs') _ (hl 0 hs') _ (hl 0 hs'))] at hsq
    exact hsq
  -- induction over the strips
  have hC : ∀ i ≤ N, chain (D.loc g) (fun k ↦ (unif N i, unif N k)) N =
      chain (D.loc g) (fun k ↦ (unif N 0, unif N k)) N := by
    intro i
    induction i with
    | zero => exact fun _ ↦ rfl
    | succ i ih =>
      intro hi
      rw [← ih (by omega)]
      exact (hB i (by omega) _ (left_mem_Icc.2 (unif_le N i)) _
        (right_mem_Icc.2 (unif_le N i))).symm
  obtain ⟨n, rfl⟩ : ∃ n, N = n + 1 := ⟨N - 1, by omega⟩
  have h0 := hA 0 hN _ (left_mem_Icc.2 (unif_le (n + 1) 0))
  have h1 := hA n (by omega) _ (right_mem_Icc.2 (unif_le (n + 1) n))
  rw [hC (n + 1) le_rfl, ← h0, unif_zero, unif_self hN] at h1
  exact h1.symm

/-- A path homotopy, extended to the plane: constant in each variable outside `[0, 1]`. -/
noncomputable def _root_.ProjectEpisteme.AlgD.FundGpd.planeExt {x y : X} {p q : Path x y}
    (H : Path.Homotopy p q) : C(ℝ × ℝ, X) :=
  ⟨fun z ↦ H (projIcc 0 1 zero_le_one z.1, projIcc 0 1 zero_le_one z.2),
    (map_continuous H).comp ((continuous_projIcc.comp continuous_fst).prodMk
      (continuous_projIcc.comp continuous_snd))⟩

/-- Homotopic paths have the same value. -/
theorem lineVal_eq_of_homotopy (hU : IsOpen U) (hV : IsOpen V) (hUV : U ∪ V = univ) {x y : X}
    {p q : Path x y} (H : Path.Homotopy p q) : D.lineVal p.extend = D.lineVal q.extend := by
  have h0 : rowMap (planeExt H) 0 = p.extend := by
    ext t
    change H (projIcc 0 1 zero_le_one 0, projIcc 0 1 zero_le_one t) = _
    rw [projIcc_left]
    exact H.apply_zero _
  have h1 : rowMap (planeExt H) 1 = q.extend := by
    ext t
    change H (projIcc 0 1 zero_le_one 1, projIcc 0 1 zero_le_one t) = _
    rw [projIcc_right]
    exact H.apply_one _
  rw [← h0, ← h1]
  refine D.lineVal_rowMap_eq hU hV hUV (planeExt H) (x := x) (y := y) (fun z hz ↦ ?_) fun z hz ↦ ?_
  · change H (_, projIcc 0 1 zero_le_one z.2) = x
    rw [projIcc_of_le_left _ hz]
    exact H.source _
  · change H (_, projIcc 0 1 zero_le_one z.2) = y
    rw [projIcc_of_right_le _ hz]
    exact H.target _

/-! ## Concatenation -/

omit [TopologicalSpace X] [Semigroup M] [Inhabited M] in
theorem _root_.ProjectEpisteme.AlgD.FundGpd.mul_lineMap_add (c d a b t : ℝ) :
    c * AffineMap.lineMap a b t + d = AffineMap.lineMap (c * a + d) (c * b + d) t := by
  simp only [AffineMap.lineMap_apply_ring']
  ring

omit [TopologicalSpace X] [Semigroup M] [Inhabited M] in
theorem _root_.ProjectEpisteme.AlgD.FundGpd.lineMap_le {a b c : ℝ} (ha : a ≤ c) (hb : b ≤ c)
    (t : I) : AffineMap.lineMap a b (t : ℝ) ≤ c := by
  rw [AffineMap.lineMap_apply_ring]
  nlinarith [mul_le_mul_of_nonneg_left ha (sub_nonneg.2 t.2.2),
    mul_le_mul_of_nonneg_left hb t.2.1]

omit [TopologicalSpace X] [Semigroup M] [Inhabited M] in
theorem _root_.ProjectEpisteme.AlgD.FundGpd.le_lineMap {a b c : ℝ} (ha : c ≤ a) (hb : c ≤ b)
    (t : I) : c ≤ AffineMap.lineMap a b (t : ℝ) := by
  rw [AffineMap.lineMap_apply_ring]
  nlinarith [mul_le_mul_of_nonneg_left ha (sub_nonneg.2 t.2.2),
    mul_le_mul_of_nonneg_left hb t.2.1]

omit [TopologicalSpace X] [Semigroup M] [Inhabited M] in
theorem _root_.ProjectEpisteme.AlgD.FundGpd.two_mul_unif {N : ℕ} (hN : 0 < N) (k : ℕ) :
    2 * unif (N + N) k = unif N k := by
  have : (N : ℝ) ≠ 0 := by positivity
  unfold unif
  push_cast
  field_simp
  ring

omit [TopologicalSpace X] [Semigroup M] [Inhabited M] in
theorem _root_.ProjectEpisteme.AlgD.FundGpd.two_mul_unif_add {N : ℕ} (hN : 0 < N) (k : ℕ) :
    2 * unif (N + N) (N + k) - 1 = unif N k := by
  have : (N : ℝ) ≠ 0 := by positivity
  unfold unif
  push_cast
  field_simp
  ring

omit [Semigroup M] [Inhabited M] in
theorem _root_.ProjectEpisteme.AlgD.FundGpd.extend_trans_lineMap_left {x y z : X} (p : Path x y)
    (q : Path y z) {N : ℕ} (hN : 0 < N) {k k' : ℕ} (hk : k ≤ N) (hk' : k' ≤ N) (t : I) :
    (p.trans q).extend (AffineMap.lineMap (unif (N + N) k) (unif (N + N) k') (t : ℝ)) =
      p.extend (AffineMap.lineMap (unif N k) (unif N k') (t : ℝ)) := by
  have h : ∀ j ≤ N, unif (N + N) j ≤ 1 / 2 := fun j hj ↦ by
    have h1 := two_mul_unif hN j
    have h2 := (unif_mem_unit hN hj).2
    linarith
  rw [Path.extend_trans_of_le_half _ _ (lineMap_le (h k hk) (h k' hk') t)]
  congr 1
  have := mul_lineMap_add 2 0 (unif (N + N) k) (unif (N + N) k') t
  simp only [add_zero, two_mul_unif hN] at this
  exact this

omit [Semigroup M] [Inhabited M] in
theorem _root_.ProjectEpisteme.AlgD.FundGpd.extend_trans_lineMap_right {x y z : X} (p : Path x y)
    (q : Path y z) {N : ℕ} (hN : 0 < N) (k k' : ℕ) (t : I) :
    (p.trans q).extend (AffineMap.lineMap (unif (N + N) (N + k)) (unif (N + N) (N + k')) (t : ℝ)) =
      q.extend (AffineMap.lineMap (unif N k) (unif N k') (t : ℝ)) := by
  have h : ∀ j : ℕ, 1 / 2 ≤ unif (N + N) (N + j) := fun j ↦ by
    have h1 := two_mul_unif_add hN j
    have h2 : 0 ≤ unif N j := by unfold unif; positivity
    linarith
  rw [Path.extend_trans_of_half_le _ _ (le_lineMap (h k) (h k') t)]
  congr 1
  have := mul_lineMap_add 2 (-1) (unif (N + N) (N + k)) (unif (N + N) (N + k')) t
  simp only [← sub_eq_add_neg, two_mul_unif_add hN] at this
  exact this

/-- The value of a concatenation is the product of the values. -/
theorem lineVal_trans (hU : IsOpen U) (hV : IsOpen V) (hUV : U ∪ V = univ) {x y z : X}
    (p : Path x y) (q : Path y z) :
    D.lineVal (p.trans q).extend = D.lineVal p.extend * D.lineVal q.extend := by
  obtain ⟨N₁, h₁, hs₁⟩ := exists_smallPart hU hV hUV p.extend
  obtain ⟨N₂, h₂, hs₂⟩ := exists_smallPart hU hV hUV q.extend
  obtain ⟨N₃, h₃, hs₃⟩ := exists_smallPart hU hV hUV (p.trans q).extend
  obtain ⟨N, hN, hN₁, hN₂, hN₃⟩ : ∃ N, 0 < N ∧ N₁ ≤ N ∧ N₂ ≤ N ∧ N₃ ≤ N + N :=
    ⟨N₁ + N₂ + N₃, by omega, by omega, by omega, by omega⟩
  have hp := hs₁ N hN₁
  have hq := hs₂ N hN₂
  rw [D.lineVal_eq _ (by omega) (hs₃ (N + N) hN₃), D.lineVal_eq _ hN hp, D.lineVal_eq _ hN hq]
  have e1 : chain (D.loc (p.trans q).extend) (unif (N + N)) N =
      chain (D.loc p.extend) (unif N) N :=
    chain_congr (D.loc_congr _ _ fun t ↦ extend_trans_lineMap_left p q hN (by omega) (by omega) t)
      fun k hk ↦ D.loc_congr _ _ fun t ↦
        extend_trans_lineMap_left p q hN (by omega) (by omega) t
  have e2 : D.loc q.extend (unif N 0) (unif N 0) = D.loc p.extend (unif N N) (unif N N) :=
    D.loc_congr _ _ fun t ↦ by simp [unif_zero, unif_self hN]
  rw [chain_add (L' := D.loc q.extend) (t' := unif N) N N, e1]
  · rw [e1, e2]
    exact D.chain_unif_mul_self _ hN hp le_rfl
  · exact fun k _ ↦ D.loc_congr _ _ fun t ↦ extend_trans_lineMap_right p q hN k (k + 1) t

/-! ## Paths inside one of the two sets -/

theorem lineVal_extend_of_left {x y : X} (γ : Path x y) (h : ∀ t, γ t ∈ U) :
    D.lineVal γ.extend = D.onU (.mk (pathIn γ h)) := by
  have hs : SmallPart U V γ.extend 1 := fun k _ ↦ Or.inl fun z _ ↦ h _
  rw [D.lineVal_eq _ one_pos hs]
  change D.loc _ (unif 1 0) (unif 1 0) * D.loc _ (unif 1 0) (unif 1 (0 + 1)) = _
  rw [D.loc_mul_loc_unif _ hs one_pos (left_mem_Icc.2 (unif_le 1 0))
    (left_mem_Icc.2 (unif_le 1 0)) (right_mem_Icc.2 (unif_le 1 0)), ← D.val_of_left γ h]
  refine D.val_congr _ _ fun t ↦ ?_
  change γ.extend (AffineMap.lineMap (unif 1 0) (unif 1 (0 + 1)) (t : ℝ)) = γ t
  rw [← γ.extend_extends' t]
  congr 1
  simp [unif, AffineMap.lineMap_apply_ring']

theorem lineVal_extend_of_right {x y : X} (γ : Path x y) (h : ∀ t, γ t ∈ V) :
    D.lineVal γ.extend = D.onV (.mk (pathIn γ h)) := by
  have hs : SmallPart U V γ.extend 1 := fun k _ ↦ Or.inr fun z _ ↦ h _
  rw [D.lineVal_eq _ one_pos hs]
  change D.loc _ (unif 1 0) (unif 1 0) * D.loc _ (unif 1 0) (unif 1 (0 + 1)) = _
  rw [D.loc_mul_loc_unif _ hs one_pos (left_mem_Icc.2 (unif_le 1 0))
    (left_mem_Icc.2 (unif_le 1 0)) (right_mem_Icc.2 (unif_le 1 0)), ← D.val_of_right γ h]
  refine D.val_congr _ _ fun t ↦ ?_
  change γ.extend (AffineMap.lineMap (unif 1 0) (unif 1 (0 + 1)) (t : ℝ)) = γ t
  rw [← γ.extend_extends' t]
  congr 1
  simp [unif, AffineMap.lineMap_apply_ring']

/-! ## The extension to the path classes of `X` -/

/-- The extension of the local data to the path classes of `X = U ∪ V`. -/
noncomputable def ext (hU : IsOpen U) (hV : IsOpen V) (hUV : U ∪ V = univ) {x y : X}
    (P : Path.Homotopic.Quotient x y) : M :=
  Quot.lift (fun γ : Path x y ↦ D.lineVal γ.extend)
    (fun _ _ h ↦ by
      obtain ⟨H⟩ := h
      exact D.lineVal_eq_of_homotopy hU hV hUV H) P

theorem ext_trans (hU : IsOpen U) (hV : IsOpen V) (hUV : U ∪ V = univ) {x y z : X}
    (P : Path.Homotopic.Quotient x y) (Q : Path.Homotopic.Quotient y z) :
    D.ext hU hV hUV (P.trans Q) = D.ext hU hV hUV P * D.ext hU hV hUV Q := by
  induction P using Path.Homotopic.Quotient.ind with | mk p =>
  induction Q using Path.Homotopic.Quotient.ind with | mk q =>
  exact D.lineVal_trans hU hV hUV p q

theorem ext_map_left (hU : IsOpen U) (hV : IsOpen V) (hUV : U ∪ V = univ) {x y : U}
    (P : Path.Homotopic.Quotient x y) :
    D.ext hU hV hUV (P.map (ContinuousMap.subtypeVal U)) = D.onU P := by
  induction P using Path.Homotopic.Quotient.ind with | mk p =>
  exact D.lineVal_extend_of_left (p.map continuous_subtype_val) fun t ↦ (p t).2

theorem ext_map_right (hU : IsOpen U) (hV : IsOpen V) (hUV : U ∪ V = univ) {x y : V}
    (P : Path.Homotopic.Quotient x y) :
    D.ext hU hV hUV (P.map (ContinuousMap.subtypeVal V)) = D.onV P := by
  induction P using Path.Homotopic.Quotient.ind with | mk p =>
  exact D.lineVal_extend_of_right (p.map continuous_subtype_val) fun t ↦ (p t).2

end VKData

/-! ## Path classes of `X` are generated by those of `U` and `V` -/

/-- A property of path classes of `X = U ∪ V` that holds for the images of the path classes of
`U` and of `V`, and is closed under concatenation, holds for every path class. -/
theorem quotient_induction {U V : Set X} (hU : IsOpen U) (hV : IsOpen V) (hUV : U ∪ V = univ)
    {C : ∀ {x y : X}, Path.Homotopic.Quotient x y → Prop}
    (hCU : ∀ {x y : U} (P : Path.Homotopic.Quotient x y), C (P.map (ContinuousMap.subtypeVal U)))
    (hCV : ∀ {x y : V} (P : Path.Homotopic.Quotient x y), C (P.map (ContinuousMap.subtypeVal V)))
    (hC : ∀ {x y z : X} (P : Path.Homotopic.Quotient x y) (Q : Path.Homotopic.Quotient y z),
      C P → C Q → C (P.trans Q))
    {x y : X} (P : Path.Homotopic.Quotient x y) : C P := by
  have hsmall : ∀ {x y : X} (p : Path x y), ((∀ t, p t ∈ U) ∨ ∀ t, p t ∈ V) →
      C (Path.Homotopic.Quotient.mk p) := by
    intro x y p h
    rcases h with h | h
    · exact hCU (.mk (pathIn p h))
    · exact hCV (.mk (pathIn p h))
  have hcongr : ∀ {x y x' y' : X} (p : Path x y) (q : Path x' y'), (∀ t, p t = q t) →
      C (Path.Homotopic.Quotient.mk p) → C (Path.Homotopic.Quotient.mk q) := by
    intro x y x' y' p q h hp
    obtain rfl : x = x' := by rw [← p.source, ← q.source, h]
    obtain rfl : y = y' := by rw [← p.target, ← q.target, h]
    obtain rfl : p = q := Path.ext (funext h)
    exact hp
  induction P using Path.Homotopic.Quotient.ind with | mk γ =>
  obtain ⟨N, hN, hs⟩ := exists_smallPart hU hV hUV γ.extend
  have hs := hs N le_rfl
  have key : ∀ n ≤ N, C (Path.Homotopic.Quotient.mk
      ((Path.segment (0 : ℝ) (unif N n)).map γ.extend.continuous)) := by
    intro n
    induction n with
    | zero =>
      intro _
      refine hsmall _ ((hs 0 hN).imp (fun h t ↦ h _ ?_) fun h t ↦ h _ ?_) <;>
      · rw [← unif_zero N]
        exact segment_mem (convex_Icc _ _) (left_mem_Icc.2 (unif_le N 0))
          (left_mem_Icc.2 (unif_le N 0)) t
    | succ n ih =>
      intro hn
      have e : Path.Homotopic.Quotient.mk
          ((Path.segment (0 : ℝ) (unif N (n + 1))).map γ.extend.continuous) =
          (Path.Homotopic.Quotient.mk
            ((Path.segment (0 : ℝ) (unif N n)).map γ.extend.continuous)).trans
          (Path.Homotopic.Quotient.mk
            ((Path.segment (unif N n) (unif N (n + 1))).map γ.extend.continuous)) := by
        rw [← Path.Homotopic.Quotient.mk_trans, ← Path.map_trans]
        exact Quotient.sound ((SimplyConnectedSpace.paths_homotopic _ _).map γ.extend)
      rw [e]
      refine hC _ _ (ih (by omega))
        (hsmall _ ((hs n (by omega)).imp (fun h t ↦ h _ ?_) fun h t ↦ h _ ?_)) <;>
      · exact segment_mem (convex_Icc _ _) (left_mem_Icc.2 (unif_le N n))
          (right_mem_Icc.2 (unif_le N n)) t
  refine hcongr _ γ (fun t ↦ ?_) (key N le_rfl)
  change γ.extend (AffineMap.lineMap 0 (unif N N) (t : ℝ)) = γ t
  rw [← γ.extend_extends' t, unif_self hN]
  congr 1
  simp [AffineMap.lineMap_apply_ring']

/-! ## Axiom audit

No declaration of this module carries a source ID. The main results must still depend only on
Lean's standard axioms. The expected output is pinned with `#guard_msgs`, so `lake build` fails
if it changes. -/

/-- info: 'ProjectEpisteme.AlgD.FundGpd.VKData.ext_trans' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms VKData.ext_trans

/-- info: 'ProjectEpisteme.AlgD.FundGpd.VKData.ext_map_left' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms VKData.ext_map_left

/-- info: 'ProjectEpisteme.AlgD.FundGpd.VKData.ext_map_right' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms VKData.ext_map_right

/-- info: 'ProjectEpisteme.AlgD.FundGpd.quotient_induction' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms quotient_induction

end ProjectEpisteme.AlgD.FundGpd
