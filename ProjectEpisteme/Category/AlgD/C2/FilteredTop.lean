/-
Copyright (c) 2026 Masahiko G. Yamada. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.CategoryTheory.Functor.OfSequence
public import Mathlib.CategoryTheory.Limits.ConcreteCategory.Basic
public import Mathlib.CategoryTheory.Limits.Shapes.Equalizers
public import Mathlib.Topology.Category.TopCat.Limits.Basic
public import Mathlib.Topology.Connected.TotallyDisconnected
public import Mathlib.Topology.Order.IntermediateValue
public import Mathlib.Topology.MetricSpace.Pseudo.Lemmas

/-!
# alg-d, Chapter 2: フィルター圏, 例 12 (a counterexample in `Top`)

Source: alg-d, 「全ての概念はKan拡張である」, Chapter 2, `filtered.pdf`
(<https://alg-d.com/math/kan_extension/filtered.pdf>), printed date 2026-08-11, 例 12.

The source builds a diagram `T : ℕ × (0 ⇉ 1) → Top`:

* `T (i, 0) := [0, 1/(i+1)]`;
* `T (i, 1) := (T (i, 0) ⊔ T (i, 0))/∼`, where `∼` glues the two copies of `0` and the two
  copies of `1/(i+1)` (a circle);
* `f i, g i : T (i, 0) → T (i, 1)` are the two canonical injections;
* `h i : T (i, 0) → T (i+1, 0)` is `x ↦ min x (1/(i+2))`, and `k i := h i ⊔ h i` on the quotient.

It then shows that `colim_i lim_j T (i, j)` is the two-point discrete space, while
`lim_j colim_i T (i, j)` is the Sierpiński space, so the two are not isomorphic: in `Top`,
finite limits need not commute with filtered colimits.

Here `T` is the curried functor `diagram : ℕ ⥤ WalkingParallelPair ⥤ TopCat`, built with
`Functor.ofSequence`. The quotient `T (i, 1)` is the quotient of the topological sum by the
kernel of `φ i`, which remembers the coordinate and whether the point is an interior point
of the second copy. This kernel is exactly the source's relation `∼`.

The proof of the main theorem `isEmpty_colimLim_iso_limColim` uses a topological invariant:

* each `lim_j T (i, j)` is discrete (the equalizer of `f i` and `g i` lies over the two
  endpoints), so the colimit, which carries the final topology, is discrete
  (`discreteTopology_colimLim`);
* the colimit inclusions give a continuous map `[0, 1] → lim_j colim_i T (i, j)` that sends
  `0` and `1` to different points (a cocone to the Sierpiński space `Prop` separates them),
  so that space is not discrete (`not_discreteTopology_limColim`).

The source's explicit computation of both spaces is formalized after the main theorem. The
source's `X = {a, b}` with opens `∅`, `{b}`, `X` is the Sierpiński space `Prop`, with
`a = False` and `b = True` (`isOpen_sierpinski_iff`), and the two-point discrete space is
`Bool`:

* `colim_i T (i, 0) ≅ X` (`colimPIsoSierpinski`) and `colim_i T (i, 1) ≅ X`
  (`colimQIsoSierpinski`). In both colimits the points over `0` form one class and all other
  points form the other one, which is the open point. The cocones `x ↦ (0 < x)` to `Prop` are
  colimit cocones: a compatible family of maps is constant on each class, and the induced map
  out of `Prop` is continuous because an open set containing the class of `0` pulls back to an
  open subset of `[0, 1]` containing `0`, and such a subset contains a positive point, since
  `{0}` is not open in the connected space `[0, 1]`;
* under these identifications both maps `colim_i T (i, 0) → colim_i T (i, 1)` are the identity
  of `X` (`map_left_eq_id_sierpinski`, `map_right_eq_id_sierpinski`), so their equalizer is
  `lim_j colim_i T (i, j) ≅ X` (`limColimIsoSierpinski`);
* `lim_j T (i, j) ≅ Bool` (`limitStageIsoBool`) and `colim_i lim_j T (i, j) ≅ Bool`
  (`colimLimIsoBool`).
-/

@[expose] public section

noncomputable section

namespace ProjectEpisteme.AlgD.Filtered.TopExample

open CategoryTheory Limits Topology WalkingParallelPair WalkingParallelPairHom

/-- The right endpoint `1/(i+1)` of `T (i, 0)`. -/
def r (i : ℕ) : ℝ := 1 / (i + 1)

lemma r_pos (i : ℕ) : 0 < r i := by unfold r; positivity

lemma r_zero : r 0 = 1 := by simp [r]

lemma r_succ_lt (i : ℕ) : r (i + 1) < r i := by
  unfold r
  apply one_div_lt_one_div_of_lt (by positivity)
  push_cast
  linarith

lemma r_antitone : Antitone r := fun i j hij ↦ by
  unfold r
  apply one_div_le_one_div_of_le (by positivity)
  exact_mod_cast Nat.add_le_add_right hij 1

/-- `T (i, 0) = [0, 1/(i+1)]`. -/
abbrev T0 (i : ℕ) : TopCat.{0} := TopCat.of (Set.Icc (0 : ℝ) (r i))

/-- The map whose kernel is the source's relation `∼` on `T (i, 0) ⊔ T (i, 0)`: it keeps the
coordinate and records whether the point is an interior point of the second copy. -/
def φ (i : ℕ) : Set.Icc (0 : ℝ) (r i) ⊕ Set.Icc (0 : ℝ) (r i) → ℝ × Prop :=
  Sum.elim (fun x ↦ ((x : ℝ), False)) (fun x ↦ ((x : ℝ), 0 < (x : ℝ) ∧ (x : ℝ) < r i))

/-- `T (i, 1) = (T (i, 0) ⊔ T (i, 0))/∼`, a circle. -/
abbrev T1 (i : ℕ) : TopCat.{0} := TopCat.of (Quotient (Setoid.ker (φ i)))

/-- The first canonical injection `f i : T (i, 0) → T (i, 1)`. -/
def f (i : ℕ) : T0 i ⟶ T1 i :=
  TopCat.ofHom ⟨fun x ↦ Quotient.mk _ (Sum.inl x), continuous_quotient_mk'.comp continuous_inl⟩

/-- The second canonical injection `g i : T (i, 0) → T (i, 1)`. -/
def g (i : ℕ) : T0 i ⟶ T1 i :=
  TopCat.ofHom ⟨fun x ↦ Quotient.mk _ (Sum.inr x), continuous_quotient_mk'.comp continuous_inr⟩

/-- The underlying function of `h i`, `x ↦ min x (1/(i+2))`. -/
def hFun (i : ℕ) (x : Set.Icc (0 : ℝ) (r i)) : Set.Icc (0 : ℝ) (r (i + 1)) :=
  ⟨min (x : ℝ) (r (i + 1)), le_min x.2.1 (r_pos _).le, min_le_right _ _⟩

lemma continuous_hFun (i : ℕ) : Continuous (hFun i) :=
  (continuous_subtype_val.min continuous_const).subtype_mk _

/-- `h i : T (i, 0) → T (i+1, 0)`. -/
def h (i : ℕ) : T0 i ⟶ T0 (i + 1) := TopCat.ofHom ⟨hFun i, continuous_hFun i⟩

/-- How `φ` changes along `h i ⊔ h i`. -/
def ψ (i : ℕ) (p : ℝ × Prop) : ℝ × Prop := (min p.1 (r (i + 1)), p.2 ∧ p.1 < r (i + 1))

lemma φ_sumMap (i : ℕ) (a : Set.Icc (0 : ℝ) (r i) ⊕ Set.Icc (0 : ℝ) (r i)) :
    φ (i + 1) (Sum.map (hFun i) (hFun i) a) = ψ i (φ i a) := by
  rcases a with x | x
  · exact Prod.ext rfl (propext ⟨False.elim, fun hx ↦ hx.1⟩)
  · refine Prod.ext rfl (propext ⟨fun ⟨h1, h2⟩ ↦ ?_, fun ⟨⟨h1, _⟩, h3⟩ ↦ ?_⟩)
    · have hx : 0 < (x : ℝ) := (lt_min_iff.1 h1).1
      have hx' : (x : ℝ) < r (i + 1) := by
        rcases min_lt_iff.1 h2 with h | h
        · exact h
        · exact absurd h (lt_irrefl _)
      exact ⟨⟨hx, hx'.trans (r_succ_lt i)⟩, hx'⟩
    · have h3' : (x : ℝ) < r (i + 1) := h3
      change 0 < min (x : ℝ) (r (i + 1)) ∧ min (x : ℝ) (r (i + 1)) < r (i + 1)
      rw [min_eq_left h3'.le]
      exact ⟨h1, h3'⟩

lemma k_resp (i : ℕ) (a b : Set.Icc (0 : ℝ) (r i) ⊕ Set.Icc (0 : ℝ) (r i))
    (hab : (Setoid.ker (φ i)).r a b) :
    (Setoid.ker (φ (i + 1))).r (Sum.map (hFun i) (hFun i) a) (Sum.map (hFun i) (hFun i) b) :=
  show φ (i + 1) _ = φ (i + 1) _ by rw [φ_sumMap, φ_sumMap, show φ i a = φ i b from hab]

/-- `k i := h i ⊔ h i : T (i, 1) → T (i+1, 1)`. -/
def k (i : ℕ) : T1 i ⟶ T1 (i + 1) :=
  TopCat.ofHom
    ⟨Quotient.map' (s₁ := Setoid.ker (φ i)) (s₂ := Setoid.ker (φ (i + 1)))
        (Sum.map (hFun i) (hFun i)) (k_resp i),
      Continuous.quotient_map' ((continuous_hFun i).sumMap (continuous_hFun i)) (k_resp i)⟩

lemma f_comp_k (i : ℕ) : f i ≫ k i = h i ≫ f (i + 1) := TopCat.ext fun _ ↦ rfl

lemma g_comp_k (i : ℕ) : g i ≫ k i = h i ≫ g (i + 1) := TopCat.ext fun _ ↦ rfl

/-- The source's diagram `T`, curried: `diagram.obj i` is the parallel pair `f i, g i`. -/
def diagram : ℕ ⥤ WalkingParallelPair ⥤ TopCat.{0} :=
  Functor.ofSequence fun i ↦
    parallelPairHom (f i) (g i) (f (i + 1)) (g (i + 1)) (h i) (k i) (f_comp_k i) (g_comp_k i)

lemma diagram_map_succ_app_zero (i : ℕ) :
    (diagram.map (homOfLE (Nat.le_add_right i 1))).app zero = h i := by
  dsimp only [diagram]
  rw [Functor.ofSequence_map_homOfLE_succ, parallelPairHom_app_zero]

lemma diagram_map_succ_app_one (i : ℕ) :
    (diagram.map (homOfLE (Nat.le_add_right i 1))).app one = k i := by
  dsimp only [diagram]
  rw [Functor.ofSequence_map_homOfLE_succ, parallelPairHom_app_one]

/-- `f i x = g i x` exactly at the two endpoints. -/
lemma f_eq_g_iff (i : ℕ) (x : Set.Icc (0 : ℝ) (r i)) :
    f i x = g i x ↔ (x : ℝ) = 0 ∨ (x : ℝ) = r i := by
  constructor
  · intro he
    have h2 : (False : Prop) = (0 < (x : ℝ) ∧ (x : ℝ) < r i) :=
      congrArg Prod.snd (Quotient.exact he : φ i (Sum.inl x) = φ i (Sum.inr x))
    have hn : ¬ (0 < (x : ℝ) ∧ (x : ℝ) < r i) := fun hp ↦ by rw [← h2] at hp; exact hp
    rcases x.2.1.eq_or_lt with h0 | h0
    · exact Or.inl h0.symm
    · rcases x.2.2.eq_or_lt with h1 | h1
      · exact Or.inr h1
      · exact absurd ⟨h0, h1⟩ hn
  · intro hx
    refine Quotient.sound (show φ i (Sum.inl x) = φ i (Sum.inr x) from
      Prod.ext rfl (propext ⟨False.elim, fun hp ↦ ?_⟩))
    rcases hx with hx | hx
    · exact hp.1.ne' hx
    · exact hp.2.ne hx

/-! ### `colim_i lim_j T (i, j)` is discrete -/

/-- The projection `lim_j T (i, j) → T (i, 0)`. -/
def π₀ (i : ℕ) : limit (diagram.obj i) ⟶ T0 i := limit.π (diagram.obj i) zero

/-- A point of `lim_j T (i, j)` lies over one of the two endpoints of `T (i, 0)`. -/
lemma π₀_endpoint (i : ℕ) (y : (limit (diagram.obj i) : TopCat.{0})) :
    (π₀ i y : ℝ) = 0 ∨ (π₀ i y : ℝ) = r i :=
  (f_eq_g_iff i (π₀ i y)).1 (ConcreteCategory.congr_hom
    ((limit.w (diagram.obj i) left).trans (limit.w (diagram.obj i) right).symm) y)

/-- A point of `lim_j T (i, j)` is determined by its image in `T (i, 0)`. -/
lemma π₀_injective (i : ℕ) : Function.Injective (π₀ i) := fun y z hyz ↦
  Concrete.limit_ext (diagram.obj i) y z fun j ↦ by
    cases j
    · exact hyz
    · rw [← limit.w (diagram.obj i) left]
      exact congrArg ((diagram.obj i).map left) hyz

lemma discreteTopology_limit_stage (i : ℕ) :
    DiscreteTopology (limit (diagram.obj i) : TopCat.{0}) := by
  refine discreteTopology_iff_isOpen_singleton.2 fun x ↦ ?_
  rcases π₀_endpoint i x with hx | hx
  · have hU : IsOpen (π₀ i ⁻¹' {y | (y : ℝ) < r i}) :=
      (isOpen_lt continuous_subtype_val continuous_const).preimage (π₀ i).hom.continuous
    convert hU using 1
    ext y
    constructor
    · rintro rfl
      change (π₀ i y : ℝ) < r i
      rw [hx]
      exact r_pos i
    · intro hy
      change (π₀ i y : ℝ) < r i at hy
      refine π₀_injective i (Subtype.ext ?_)
      rcases π₀_endpoint i y with h0 | h0
      · rw [h0, hx]
      · exact absurd h0 hy.ne
  · have hU : IsOpen (π₀ i ⁻¹' {y | 0 < (y : ℝ)}) :=
      (isOpen_lt continuous_const continuous_subtype_val).preimage (π₀ i).hom.continuous
    convert hU using 1
    ext y
    constructor
    · rintro rfl
      change 0 < (π₀ i y : ℝ)
      rw [hx]
      exact r_pos i
    · intro hy
      change 0 < (π₀ i y : ℝ) at hy
      refine π₀_injective i (Subtype.ext ?_)
      rcases π₀_endpoint i y with h0 | h0
      · exact absurd h0 hy.ne'
      · rw [h0, hx]

lemma discreteTopology_colimLim : DiscreteTopology (colimit (diagram ⋙ lim) : TopCat.{0}) :=
  discreteTopology_iff_isOpen_singleton.2 fun _ ↦
    (TopCat.colimit_isOpen_iff _ _).2 fun i ↦
      @isOpen_discrete _ _ (discreteTopology_limit_stage i) _

/-! ### `lim_j colim_i T (i, j)` is not discrete -/

/-- The diagram `i ↦ T (i, 0)`. -/
abbrev P : ℕ ⥤ TopCat.{0} := diagram.flip.obj zero

/-- The diagram `i ↦ T (i, 1)`. -/
abbrev Q : ℕ ⥤ TopCat.{0} := diagram.flip.obj one

lemma ιQ_succ (i : ℕ) (y : T1 i) :
    colimit.ι Q i y = colimit.ι Q (i + 1) (k i y) := by
  have h1 := ConcreteCategory.congr_hom (colimit.w Q (homOfLE (Nat.le_add_right i 1))) y
  have h2 : Q.map (homOfLE (Nat.le_add_right i 1)) = k i := diagram_map_succ_app_one i
  rw [← h1, h2]
  rfl

/-- In `colim_i T (i, 1)`, the images of `f i x` and `g i x` agree once `h` has pushed `x`
to an endpoint. -/
lemma ιQ_f_eq_ιQ_g (n : ℕ) : ∀ (i : ℕ) (x : Set.Icc (0 : ℝ) (r i)),
    ((x : ℝ) = 0 ∨ r (i + n) ≤ x) → colimit.ι Q i (f i x) = colimit.ι Q i (g i x) := by
  induction n with
  | zero =>
    intro i x hx
    refine congrArg (colimit.ι Q i) ((f_eq_g_iff i x).2 ?_)
    rcases hx with hx | hx
    · exact Or.inl hx
    · exact Or.inr (le_antisymm x.2.2 hx)
  | succ n ih =>
    intro i x hx
    rw [ιQ_succ i (f i x), ιQ_succ i (g i x)]
    refine ih (i + 1) (hFun i x) ?_
    change min (x : ℝ) (r (i + 1)) = 0 ∨ r (i + 1 + n) ≤ min (x : ℝ) (r (i + 1))
    rcases hx with hx | hx
    · left
      rw [hx]
      exact min_eq_left (r_pos _).le
    · right
      rw [show i + 1 + n = i + (n + 1) by omega]
      exact le_min hx (r_antitone (by omega))

lemma ιQ_f_eq_ιQ_g_zero : f 0 ≫ colimit.ι Q 0 = g 0 ≫ colimit.ι Q 0 := by
  refine TopCat.ext fun x ↦ ?_
  rcases x.2.1.eq_or_lt with hx | hx
  · exact ιQ_f_eq_ιQ_g 0 0 x (Or.inl hx.symm)
  · obtain ⟨n, hn⟩ := exists_nat_one_div_lt hx
    refine ιQ_f_eq_ιQ_g n 0 x (Or.inr ?_)
    change 1 / ((0 + n : ℕ) + 1 : ℝ) ≤ x
    simpa using hn.le

/-- The cone over `j ↦ colim_i T (i, j)` with apex `T (0, 0) = [0, 1]` given by the colimit
inclusions at stage `0`. -/
def pathCone : Cone (diagram.flip ⋙ colim) :=
  (Cone.postcompose (diagramIsoParallelPair (diagram.flip ⋙ colim)).inv).obj
    (Fork.ofι (colimit.ι P 0) (by
      change colimit.ι P 0 ≫ colimMap (diagram.flip.map left) =
        colimit.ι P 0 ≫ colimMap (diagram.flip.map right)
      rw [ι_colimMap, ι_colimMap]
      exact ιQ_f_eq_ιQ_g_zero))

/-- The map `T (i, 0) → Prop`, `x ↦ (0 < x)`, to the Sierpiński space. -/
def sApp (i : ℕ) : T0 i ⟶ TopCat.of Prop :=
  TopCat.ofHom ⟨fun x ↦ 0 < (x : ℝ),
    continuous_Prop.2 (isOpen_lt continuous_const continuous_subtype_val)⟩

lemma h_comp_sApp (i : ℕ) : h i ≫ sApp (i + 1) = sApp i :=
  TopCat.ext fun x ↦ show (0 < min (x : ℝ) (r (i + 1))) = (0 < (x : ℝ)) from
    propext ⟨fun hx ↦ (lt_min_iff.1 hx).1, fun hx ↦ lt_min hx (r_pos _)⟩

/-- The Sierpiński-valued cocone on `i ↦ T (i, 0)`, `x ↦ (0 < x)`. -/
def sierpinskiCocone : Cocone P where
  pt := TopCat.of Prop
  ι := NatTrans.ofSequence (F := P) (G := (Functor.const ℕ).obj (TopCat.of Prop)) sApp
    (fun i ↦ (congrArg (· ≫ sApp (i + 1)) (diagram_map_succ_app_zero i)).trans
      ((h_comp_sApp i).trans (Category.comp_id _).symm))

lemma not_discreteTopology_limColim :
    ¬ DiscreteTopology (limit (diagram.flip ⋙ colim) : TopCat.{0}) := by
  intro hD
  let ψ : T0 0 ⟶ limit (diagram.flip ⋙ colim) := limit.lift _ pathCone
  have hconn : PreconnectedSpace (Set.Icc (0 : ℝ) (r 0)) :=
    Subtype.preconnectedSpace isPreconnected_Icc
  let a : Set.Icc (0 : ℝ) (r 0) := ⟨0, le_rfl, (r_pos 0).le⟩
  let b : Set.Icc (0 : ℝ) (r 0) := ⟨1, zero_le_one, r_zero.ge⟩
  have hab : ψ a = ψ b := hconn.constant ψ.hom.continuous
  have hπ : ∀ x, limit.π (diagram.flip ⋙ colim) zero (ψ x) = colimit.ι P 0 x := fun x ↦
    (ConcreteCategory.congr_hom (limit.lift_π pathCone zero) x).trans rfl
  have hP : colimit.ι P 0 a = colimit.ι P 0 b := by
    rw [← hπ, ← hπ, hab]
  have hd : ∀ x : Set.Icc (0 : ℝ) (r 0),
      (colimit.desc P sierpinskiCocone (colimit.ι P 0 x) : Prop) = (0 < (x : ℝ)) := fun x ↦
    ConcreteCategory.congr_hom (colimit.ι_desc sierpinskiCocone 0) x
  have hS := congrArg (colimit.desc P sierpinskiCocone) hP
  rw [hd, hd] at hS
  change (0 < (0 : ℝ)) = (0 < (1 : ℝ)) at hS
  exact lt_irrefl (0 : ℝ) (hS ▸ zero_lt_one)

/-- `ALGD-C2-FILTERED-12` (alg-d `filtered.pdf`, 例 12): in `Top`, finite limits and filtered
colimits need not commute. For the source's diagram `T : ℕ × (0 ⇉ 1) → Top`,
`colim_i lim_j T (i, j)` and `lim_j colim_i T (i, j)` are not isomorphic. -/
theorem isEmpty_colimLim_iso_limColim :
    IsEmpty (colimit (diagram ⋙ lim) ≅ limit (diagram.flip ⋙ colim)) :=
  ⟨fun e ↦ by
    have := discreteTopology_colimLim
    exact not_discreteTopology_limColim (TopCat.homeoOfIso e).discreteTopology⟩

/-! ## The identifications printed in the source

The source also computes the spaces. With `X = {a, b}` carrying the opens `∅`, `{b}`, `X`, it
states `colim_i T (i, 0) ≅ X` and `colim_i T (i, 1) ≅ X`, hence `lim_j colim_i T (i, j) ≅ X`,
and that `lim_j T (i, j)` and `colim_i lim_j T (i, j)` are two-point discrete spaces. Here `X`
is the Sierpiński space `Prop`, with `a = False` and `b = True`, and the two-point discrete
space is `Bool`. -/

/-! ### The Sierpiński space `X` -/

/-- A subset of `Prop` is determined by whether it contains `True` and whether it contains
`False`. -/
lemma setProp_ext (S S' : Set Prop) (hT : True ∈ S ↔ True ∈ S')
    (hF : False ∈ S ↔ False ∈ S') : S = S' := by
  ext q
  by_cases hq : q
  · rw [eq_true hq]
    exact hT
  · rw [eq_false hq]
    exact hF

/-- A subset of the Sierpiński space `Prop` is open exactly when it contains `True` as soon as
it contains `False`. -/
lemma isOpen_sierpinski_iff_imp (S : Set Prop) : IsOpen S ↔ (False ∈ S → True ∈ S) := by
  constructor
  · intro hS hF
    have hmem : S ∈ 𝓝 False := hS.mem_nhds hF
    rw [nhds_false] at hmem
    rw [Filter.mem_top.1 hmem]
    exact Set.mem_univ True
  · intro hS
    refine isOpen_iff_mem_nhds.2 fun p hp ↦ ?_
    by_cases hp' : p
    · rw [eq_true hp'] at hp ⊢
      rw [nhds_true]
      exact hp
    · rw [eq_false hp'] at hp ⊢
      rw [nhds_false, Filter.mem_top]
      exact setProp_ext S Set.univ (iff_of_true (hS hp) (Set.mem_univ _))
        (iff_of_true hp (Set.mem_univ _))

/-- The opens of the Sierpiński space `Prop` are `∅`, `{True}` and the whole space. It is the
source's space `X = {a, b}` with opens `∅`, `{b}`, `X`, for `a = False` and `b = True`. -/
theorem isOpen_sierpinski_iff (S : Set Prop) :
    IsOpen S ↔ S = ∅ ∨ S = {True} ∨ S = Set.univ := by
  constructor
  · intro hS
    by_cases hT : True ∈ S
    · by_cases hF : False ∈ S
      · exact Or.inr (Or.inr (setProp_ext S Set.univ (iff_of_true hT (Set.mem_univ _))
          (iff_of_true hF (Set.mem_univ _))))
      · exact Or.inr (Or.inl (setProp_ext S {True} (iff_of_true hT rfl)
          (iff_of_false hF (fun hmem ↦ false_ne_true hmem))))
    · exact Or.inl (setProp_ext S ∅ (iff_of_false hT (Set.notMem_empty _))
        (iff_of_false (fun hF ↦ hT ((isOpen_sierpinski_iff_imp S).1 hS hF))
          (Set.notMem_empty _)))
  · rintro (rfl | rfl | rfl)
    · exact isOpen_empty
    · exact isOpen_singleton_true
    · exact isOpen_univ

/-- A map out of the Sierpiński space `Prop` is continuous as soon as every open set that
contains the image of `False` contains the image of `True`. -/
lemma continuous_of_sierpinski {Y : Type*} [TopologicalSpace Y] (F : Prop → Y)
    (hF : ∀ U : Set Y, IsOpen U → F False ∈ U → F True ∈ U) : Continuous F :=
  continuous_def.2 fun U hU ↦ (isOpen_sierpinski_iff_imp _).2 fun h0 ↦ hF U hU h0

/-! ### `colim_i T (i, 0) ≅ X` -/

/-- The left endpoint `0` of `T (i, 0)`. -/
def leftEnd (i : ℕ) : Set.Icc (0 : ℝ) (r i) := ⟨0, le_rfl, (r_pos i).le⟩

/-- The right endpoint `1/(i+1)` of `T (i, 0)`. -/
def rightEnd (i : ℕ) : Set.Icc (0 : ℝ) (r i) := ⟨r i, (r_pos i).le, le_rfl⟩

lemma hFun_leftEnd (i : ℕ) : hFun i (leftEnd i) = leftEnd (i + 1) :=
  Subtype.ext (min_eq_left (r_pos (i + 1)).le)

lemma hFun_rightEnd (i : ℕ) : hFun i (rightEnd i) = rightEnd (i + 1) :=
  Subtype.ext (min_eq_right (r_succ_lt i).le)

/-- A family of maps out of the `T (i, 0)` that is compatible with the `h i` takes the same
value on `x` and on `h i x`. -/
lemma compat_succ {Y : TopCat.{0}} (c : ∀ i : ℕ, T0 i ⟶ Y)
    (hc : ∀ i : ℕ, h i ≫ c (i + 1) = c i) (i : ℕ) (x : Set.Icc (0 : ℝ) (r i)) :
    c i x = c (i + 1) (hFun i x) :=
  (ConcreteCategory.congr_hom (hc i) x).symm

lemma compat_leftEnd {Y : TopCat.{0}} (c : ∀ i : ℕ, T0 i ⟶ Y)
    (hc : ∀ i : ℕ, h i ≫ c (i + 1) = c i) (i : ℕ) :
    c i (leftEnd i) = c 0 (leftEnd 0) := by
  induction i with
  | zero => rfl
  | succ i ih => rw [← ih, compat_succ c hc i (leftEnd i), hFun_leftEnd]

lemma compat_rightEnd {Y : TopCat.{0}} (c : ∀ i : ℕ, T0 i ⟶ Y)
    (hc : ∀ i : ℕ, h i ≫ c (i + 1) = c i) (i : ℕ) :
    c i (rightEnd i) = c 0 (rightEnd 0) := by
  induction i with
  | zero => rfl
  | succ i ih => rw [← ih, compat_succ c hc i (rightEnd i), hFun_rightEnd]

lemma compat_of_le {Y : TopCat.{0}} (c : ∀ i : ℕ, T0 i ⟶ Y)
    (hc : ∀ i : ℕ, h i ≫ c (i + 1) = c i) (n : ℕ) :
    ∀ (i : ℕ) (x : Set.Icc (0 : ℝ) (r i)), r (i + n) ≤ x → c i x = c 0 (rightEnd 0) := by
  induction n with
  | zero =>
    intro i x hx
    rw [← compat_rightEnd c hc i]
    exact congrArg (c i) (Subtype.ext (le_antisymm x.2.2 hx))
  | succ n ih =>
    intro i x hx
    rw [compat_succ c hc i x]
    refine ih (i + 1) (hFun i x) ?_
    change r (i + 1 + n) ≤ min (x : ℝ) (r (i + 1))
    rw [show i + 1 + n = i + (n + 1) by omega]
    exact le_min hx (r_antitone (by omega))

/-- A compatible family sends every positive point to the image of the right endpoint of
`T (0, 0)`: the positive points form one class of `colim_i T (i, 0)`. -/
lemma compat_of_pos {Y : TopCat.{0}} (c : ∀ i : ℕ, T0 i ⟶ Y)
    (hc : ∀ i : ℕ, h i ≫ c (i + 1) = c i) (i : ℕ) (x : Set.Icc (0 : ℝ) (r i))
    (hx : 0 < (x : ℝ)) : c i x = c 0 (rightEnd 0) := by
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt hx
  refine compat_of_le c hc n i x (le_trans ?_ hn.le)
  exact r_antitone (Nat.le_add_left n i)

/-- A compatible family sends every `0` to the image of the left endpoint of `T (0, 0)`: the
zeros form the other class of `colim_i T (i, 0)`. -/
lemma compat_of_eq_zero {Y : TopCat.{0}} (c : ∀ i : ℕ, T0 i ⟶ Y)
    (hc : ∀ i : ℕ, h i ≫ c (i + 1) = c i) (i : ℕ) (x : Set.Icc (0 : ℝ) (r i))
    (hx : (x : ℝ) = 0) : c i x = c 0 (leftEnd 0) := by
  rw [← compat_leftEnd c hc i]
  exact congrArg (c i) (Subtype.ext hx)

/-- For a compatible family, an open set that contains the class of `0` contains the class of
the positive points. Its preimage in `T (0, 0) = [0, 1]` is open and contains `0`, and `{0}`
is not open in the connected space `[0, 1]`. -/
lemma compat_rightEnd_mem {Y : TopCat.{0}} (c : ∀ i : ℕ, T0 i ⟶ Y)
    (hc : ∀ i : ℕ, h i ≫ c (i + 1) = c i) (U : Set Y) (hU : IsOpen U)
    (h0 : c 0 (leftEnd 0) ∈ U) : c 0 (rightEnd 0) ∈ U := by
  by_contra hB
  have hconn : PreconnectedSpace (Set.Icc (0 : ℝ) (r 0)) :=
    Subtype.preconnectedSpace isPreconnected_Icc
  have hV : (c 0) ⁻¹' U = {leftEnd 0} := by
    ext x
    constructor
    · intro hx
      by_contra hne
      have hpos : 0 < (x : ℝ) := lt_of_le_of_ne x.2.1 fun h0' ↦ hne (Subtype.ext h0'.symm)
      refine hB ?_
      rw [← compat_of_pos c hc 0 x hpos]
      exact hx
    · rintro rfl
      exact h0
  have hclopen : IsClopen ({leftEnd 0} : Set (Set.Icc (0 : ℝ) (r 0))) :=
    ⟨isClosed_singleton, hV ▸ hU.preimage (c 0).hom.continuous⟩
  have hmem : rightEnd 0 ∈ ({leftEnd 0} : Set (Set.Icc (0 : ℝ) (r 0))) := by
    rw [hclopen.eq_univ (Set.singleton_nonempty _)]
    exact Set.mem_univ _
  exact (r_pos 0).ne' (congrArg Subtype.val (Set.mem_singleton_iff.1 hmem))

open scoped Classical in
/-- The map out of the Sierpiński space induced by a compatible family: `True` goes to the
class of the positive points and `False` to the class of `0`. -/
def sierpinskiDesc {Y : TopCat.{0}} (c : ∀ i : ℕ, T0 i ⟶ Y)
    (hc : ∀ i : ℕ, h i ≫ c (i + 1) = c i) : TopCat.of Prop ⟶ Y :=
  TopCat.ofHom ⟨fun p ↦ if p then c 0 (rightEnd 0) else c 0 (leftEnd 0),
    continuous_of_sierpinski _ fun U hU h0 ↦ by
      rw [ite_eq_left trivial]
      rw [ite_eq_right not_false] at h0
      exact compat_rightEnd_mem c hc U hU h0⟩

lemma sierpinskiDesc_of_pos {Y : TopCat.{0}} (c : ∀ i : ℕ, T0 i ⟶ Y)
    (hc : ∀ i : ℕ, h i ≫ c (i + 1) = c i) (p : Prop) (hp : p) :
    sierpinskiDesc c hc p = c 0 (rightEnd 0) :=
  ite_eq_left hp

lemma sierpinskiDesc_of_neg {Y : TopCat.{0}} (c : ∀ i : ℕ, T0 i ⟶ Y)
    (hc : ∀ i : ℕ, h i ≫ c (i + 1) = c i) (p : Prop) (hp : ¬ p) :
    sierpinskiDesc c hc p = c 0 (leftEnd 0) :=
  ite_eq_right hp

lemma sApp_comp_sierpinskiDesc {Y : TopCat.{0}} (c : ∀ i : ℕ, T0 i ⟶ Y)
    (hc : ∀ i : ℕ, h i ≫ c (i + 1) = c i) (i : ℕ) :
    sApp i ≫ sierpinskiDesc c hc = c i := by
  refine TopCat.ext fun x ↦ ?_
  change sierpinskiDesc c hc (0 < (x : ℝ)) = c i x
  by_cases hx : 0 < (x : ℝ)
  · rw [sierpinskiDesc_of_pos c hc _ hx, compat_of_pos c hc i x hx]
  · rw [sierpinskiDesc_of_neg c hc _ hx,
      compat_of_eq_zero c hc i x (le_antisymm (not_lt.1 hx) x.2.1)]

lemma sierpinskiDesc_uniq {Y : TopCat.{0}} (c : ∀ i : ℕ, T0 i ⟶ Y)
    (hc : ∀ i : ℕ, h i ≫ c (i + 1) = c i) (m : TopCat.of Prop ⟶ Y)
    (hm : sApp 0 ≫ m = c 0) : m = sierpinskiDesc c hc := by
  refine TopCat.ext fun p ↦ ?_
  by_cases hp : p
  · rw [sierpinskiDesc_of_pos c hc p hp, ← hm]
    exact congrArg m (propext (iff_of_true hp (r_pos 0)))
  · rw [sierpinskiDesc_of_neg c hc p hp, ← hm]
    exact congrArg m (propext (iff_of_false hp (lt_irrefl (0 : ℝ))))

/-- The legs of a cocone on `i ↦ T (i, 0)` form a compatible family. -/
lemma cocone_compat (s : Cocone P) (i : ℕ) : h i ≫ s.ι.app (i + 1) = s.ι.app i :=
  (congrArg (· ≫ s.ι.app (i + 1)) (diagram_map_succ_app_zero i)).symm.trans
    (s.w (homOfLE (Nat.le_add_right i 1)))

/-- The universal property behind `colim_i T (i, 0) ≅ X`: the cocone `x ↦ (0 < x)` from the
`T (i, 0)` to the Sierpiński space is a colimit cocone. -/
def isColimitSierpinskiCocone : IsColimit sierpinskiCocone where
  desc s := sierpinskiDesc (fun i ↦ s.ι.app i) (cocone_compat s)
  fac s j := sApp_comp_sierpinskiDesc (fun i ↦ s.ι.app i) (cocone_compat s) j
  uniq s m hm := sierpinskiDesc_uniq (fun i ↦ s.ι.app i) (cocone_compat s) m (hm 0)

/-- The source's identification `colim_i T (i, 0) ≅ X` (alg-d `filtered.pdf`, 例 12), with `X`
the Sierpiński space `Prop`. -/
def colimPIsoSierpinski : colimit P ≅ TopCat.of Prop :=
  colimit.isoColimitCocone ⟨sierpinskiCocone, isColimitSierpinskiCocone⟩

/-- The isomorphism `colim_i T (i, 0) ≅ X` sends the class of `x` to `0 < x`: the class of
`0` is the point `a = False`, and the class of the positive points is the open point
`b = True`. -/
theorem ι_colimPIsoSierpinski_hom (i : ℕ) :
    colimit.ι P i ≫ colimPIsoSierpinski.hom = sApp i :=
  colimit.isoColimitCocone_ι_hom _ i

/-! ### `colim_i T (i, 1) ≅ X` -/

/-- The map `T (i, 1) → Prop`, `[x] ↦ (0 < x)`, to the Sierpiński space. -/
def sAppQ (i : ℕ) : T1 i ⟶ TopCat.of Prop :=
  TopCat.ofHom
    ⟨Quotient.lift (fun a ↦ 0 < (φ i a).1) fun a b hab ↦
        congrArg (fun p : ℝ × Prop ↦ 0 < p.1) (hab : φ i a = φ i b),
      Continuous.quotient_lift (continuous_Prop.2 (isOpen_lt continuous_const
        (continuous_sum_dom.2 ⟨continuous_subtype_val, continuous_subtype_val⟩))) _⟩

lemma f_comp_sAppQ (i : ℕ) : f i ≫ sAppQ i = sApp i := TopCat.ext fun _ ↦ rfl

lemma g_comp_sAppQ (i : ℕ) : g i ≫ sAppQ i = sApp i := TopCat.ext fun _ ↦ rfl

lemma k_comp_sAppQ (i : ℕ) : k i ≫ sAppQ (i + 1) = sAppQ i := by
  refine TopCat.ext fun y ↦ ?_
  obtain ⟨a, rfl⟩ := Quotient.exists_rep y
  change (0 < (φ (i + 1) (Sum.map (hFun i) (hFun i) a)).1) = (0 < (φ i a).1)
  rw [φ_sumMap]
  exact propext ⟨fun hx ↦ (lt_min_iff.1 hx).1, fun hx ↦ lt_min hx (r_pos _)⟩

/-- The Sierpiński-valued cocone on `i ↦ T (i, 1)`, `[x] ↦ (0 < x)`. -/
def sierpinskiCoconeQ : Cocone Q where
  pt := TopCat.of Prop
  ι := NatTrans.ofSequence (F := Q) (G := (Functor.const ℕ).obj (TopCat.of Prop)) sAppQ
    (fun i ↦ (congrArg (· ≫ sAppQ (i + 1)) (diagram_map_succ_app_one i)).trans
      ((k_comp_sAppQ i).trans (Category.comp_id _).symm))

/-- Every point of the circle `T (i, 1)` lies on one of the two copies of `T (i, 0)`. -/
lemma exists_eq_f_or_g (i : ℕ) (y : T1 i) :
    ∃ x : Set.Icc (0 : ℝ) (r i), y = f i x ∨ y = g i x := by
  obtain ⟨a, rfl⟩ := Quotient.exists_rep y
  rcases a with x | x
  · exact ⟨x, Or.inl rfl⟩
  · exact ⟨x, Or.inr rfl⟩

lemma compat_f {Y : TopCat.{0}} (d : ∀ i : ℕ, T1 i ⟶ Y)
    (hd : ∀ i : ℕ, k i ≫ d (i + 1) = d i) (i : ℕ) :
    h i ≫ f (i + 1) ≫ d (i + 1) = f i ≫ d i := by
  rw [← Category.assoc, ← f_comp_k, Category.assoc, hd]

lemma compat_g {Y : TopCat.{0}} (d : ∀ i : ℕ, T1 i ⟶ Y)
    (hd : ∀ i : ℕ, k i ≫ d (i + 1) = d i) (i : ℕ) :
    h i ≫ g (i + 1) ≫ d (i + 1) = g i ≫ d i := by
  rw [← Category.assoc, ← g_comp_k, Category.assoc, hd]

/-- A family of maps out of the `T (i, 1)` that is compatible with the `k i` does not
distinguish the two copies of `T (i, 0)`: the two copies of a point are identified once `h`
has pushed it to an endpoint. -/
lemma f_comp_eq_g_comp {Y : TopCat.{0}} (d : ∀ i : ℕ, T1 i ⟶ Y)
    (hd : ∀ i : ℕ, k i ≫ d (i + 1) = d i) (i : ℕ) : f i ≫ d i = g i ≫ d i := by
  refine TopCat.ext fun x ↦ ?_
  by_cases hx : 0 < (x : ℝ)
  · exact (compat_of_pos (fun i ↦ f i ≫ d i) (compat_f d hd) i x hx).trans
      ((congrArg (d 0) ((f_eq_g_iff 0 (rightEnd 0)).2 (Or.inr rfl))).trans
        (compat_of_pos (fun i ↦ g i ≫ d i) (compat_g d hd) i x hx).symm)
  · have hx0 : (x : ℝ) = 0 := le_antisymm (not_lt.1 hx) x.2.1
    exact (compat_of_eq_zero (fun i ↦ f i ≫ d i) (compat_f d hd) i x hx0).trans
      ((congrArg (d 0) ((f_eq_g_iff 0 (leftEnd 0)).2 (Or.inl rfl))).trans
        (compat_of_eq_zero (fun i ↦ g i ≫ d i) (compat_g d hd) i x hx0).symm)

/-- The legs of a cocone on `i ↦ T (i, 1)` form a compatible family. -/
lemma coconeQ_compat (s : Cocone Q) (i : ℕ) : k i ≫ s.ι.app (i + 1) = s.ι.app i :=
  (congrArg (· ≫ s.ι.app (i + 1)) (diagram_map_succ_app_one i)).symm.trans
    (s.w (homOfLE (Nat.le_add_right i 1)))

/-- The universal property behind `colim_i T (i, 1) ≅ X`: the cocone `[x] ↦ (0 < x)` from the
`T (i, 1)` to the Sierpiński space is a colimit cocone. -/
def isColimitSierpinskiCoconeQ : IsColimit sierpinskiCoconeQ where
  desc s := sierpinskiDesc (fun i ↦ f i ≫ s.ι.app i)
    (compat_f (fun i ↦ s.ι.app i) (coconeQ_compat s))
  fac s j := by
    refine TopCat.ext fun y ↦ ?_
    obtain ⟨x, rfl | rfl⟩ := exists_eq_f_or_g j y
    · exact ConcreteCategory.congr_hom (sApp_comp_sierpinskiDesc (fun i ↦ f i ≫ s.ι.app i)
        (compat_f (fun i ↦ s.ι.app i) (coconeQ_compat s)) j) x
    · exact (ConcreteCategory.congr_hom (sApp_comp_sierpinskiDesc (fun i ↦ f i ≫ s.ι.app i)
        (compat_f (fun i ↦ s.ι.app i) (coconeQ_compat s)) j) x).trans
        (ConcreteCategory.congr_hom
          (f_comp_eq_g_comp (fun i ↦ s.ι.app i) (coconeQ_compat s) j) x)
  uniq s m hm := sierpinskiDesc_uniq (fun i ↦ f i ≫ s.ι.app i)
    (compat_f (fun i ↦ s.ι.app i) (coconeQ_compat s)) m
    ((congrArg (· ≫ m) (f_comp_sAppQ 0)).symm.trans
      ((Category.assoc _ _ _).trans (congrArg (f 0 ≫ ·) (hm 0))))

/-- The source's identification `colim_i T (i, 1) ≅ X` (alg-d `filtered.pdf`, 例 12), with `X`
the Sierpiński space `Prop`. -/
def colimQIsoSierpinski : colimit Q ≅ TopCat.of Prop :=
  colimit.isoColimitCocone ⟨sierpinskiCoconeQ, isColimitSierpinskiCoconeQ⟩

/-- The isomorphism `colim_i T (i, 1) ≅ X` sends the class of `[x]` to `0 < x`: the class of
the glued `0` is the point `a = False`, and all other points form the open point
`b = True`. -/
theorem ι_colimQIsoSierpinski_hom (i : ℕ) :
    colimit.ι Q i ≫ colimQIsoSierpinski.hom = sAppQ i :=
  colimit.isoColimitCocone_ι_hom _ i

/-! ### `lim_j colim_i T (i, j) ≅ X` -/

lemma map_left_comp_colimQIsoSierpinski_hom :
    (diagram.flip ⋙ colim).map left ≫ colimQIsoSierpinski.hom = colimPIsoSierpinski.hom := by
  refine colimit.hom_ext fun i ↦ ?_
  change colimit.ι P i ≫ colimMap (diagram.flip.map left) ≫ colimQIsoSierpinski.hom = _
  rw [ι_colimMap_assoc, ι_colimQIsoSierpinski_hom, ι_colimPIsoSierpinski_hom]
  exact f_comp_sAppQ i

lemma map_right_comp_colimQIsoSierpinski_hom :
    (diagram.flip ⋙ colim).map right ≫ colimQIsoSierpinski.hom = colimPIsoSierpinski.hom := by
  refine colimit.hom_ext fun i ↦ ?_
  change colimit.ι P i ≫ colimMap (diagram.flip.map right) ≫ colimQIsoSierpinski.hom = _
  rw [ι_colimMap_assoc, ι_colimQIsoSierpinski_hom, ι_colimPIsoSierpinski_hom]
  exact g_comp_sAppQ i

/-- Under the identifications of both colimits with `X`, the map `colim_i f i` between them
is the identity of `X`. -/
theorem map_left_eq_id_sierpinski :
    colimPIsoSierpinski.inv ≫ (diagram.flip ⋙ colim).map left ≫ colimQIsoSierpinski.hom =
      𝟙 (TopCat.of Prop) := by
  rw [map_left_comp_colimQIsoSierpinski_hom, Iso.inv_hom_id]

/-- Under the identifications of both colimits with `X`, the map `colim_i g i` between them
is the identity of `X`. -/
theorem map_right_eq_id_sierpinski :
    colimPIsoSierpinski.inv ≫ (diagram.flip ⋙ colim).map right ≫ colimQIsoSierpinski.hom =
      𝟙 (TopCat.of Prop) := by
  rw [map_right_comp_colimQIsoSierpinski_hom, Iso.inv_hom_id]

lemma colimPIsoSierpinski_inv_comp_map_left :
    colimPIsoSierpinski.inv ≫ (diagram.flip ⋙ colim).map left = colimQIsoSierpinski.inv := by
  rw [Iso.inv_comp_eq, Iso.eq_comp_inv]
  exact map_left_comp_colimQIsoSierpinski_hom

lemma colimPIsoSierpinski_inv_comp_map_right :
    colimPIsoSierpinski.inv ≫ (diagram.flip ⋙ colim).map right = colimQIsoSierpinski.inv := by
  rw [Iso.inv_comp_eq, Iso.eq_comp_inv]
  exact map_right_comp_colimQIsoSierpinski_hom

/-- The cone over `j ↦ colim_i T (i, j)` with apex `X`, whose legs are the inverses of the
identifications of the two colimits with `X`. -/
def sierpinskiCone : Cone (diagram.flip ⋙ colim) where
  pt := TopCat.of Prop
  π :=
    { app := fun j ↦ match j with
        | zero => colimPIsoSierpinski.inv
        | one => colimQIsoSierpinski.inv
      naturality := by
        intro j j' u
        cases u with
        | left => exact (Category.id_comp _).trans colimPIsoSierpinski_inv_comp_map_left.symm
        | right => exact (Category.id_comp _).trans colimPIsoSierpinski_inv_comp_map_right.symm
        | id j =>
          change 𝟙 _ ≫ _ = _ ≫ (diagram.flip ⋙ colim).map (𝟙 j)
          rw [CategoryTheory.Functor.map_id, Category.id_comp, Category.comp_id] }

/-- The universal property behind `lim_j colim_i T (i, j) ≅ X`: the two parallel maps agree,
so their equalizer is all of `colim_i T (i, 0) ≅ X`. -/
def isLimitSierpinskiCone : IsLimit sierpinskiCone where
  lift s := s.π.app zero ≫ colimPIsoSierpinski.hom
  fac s j := by
    cases j
    · exact (Category.assoc _ _ _).trans
        ((congrArg (s.π.app zero ≫ ·) colimPIsoSierpinski.hom_inv_id).trans
          (Category.comp_id _))
    · exact (Category.assoc _ _ _).trans
        ((congrArg (s.π.app zero ≫ ·) ((Iso.eq_comp_inv colimQIsoSierpinski).2
          map_left_comp_colimQIsoSierpinski_hom).symm).trans (s.w left))
  uniq s m hm := ((Iso.eq_comp_inv colimPIsoSierpinski).1 (hm zero).symm).symm

/-- The source's identification `lim_j colim_i T (i, j) ≅ X` (alg-d `filtered.pdf`, 例 12),
with `X` the Sierpiński space `Prop`. -/
def limColimIsoSierpinski : limit (diagram.flip ⋙ colim) ≅ TopCat.of Prop :=
  limit.isoLimitCone ⟨sierpinskiCone, isLimitSierpinskiCone⟩

/-- The isomorphism `lim_j colim_i T (i, j) ≅ X` is the projection to `colim_i T (i, 0)`
followed by the identification of that colimit with `X`. -/
theorem limColimIsoSierpinski_hom :
    limColimIsoSierpinski.hom =
      limit.π (diagram.flip ⋙ colim) zero ≫ colimPIsoSierpinski.hom :=
  (Iso.comp_inv_eq colimPIsoSierpinski).1
    (limit.isoLimitCone_hom_π ⟨sierpinskiCone, isLimitSierpinskiCone⟩ zero)

/-! ### `colim_i lim_j T (i, j)` is the two-point discrete space -/

/-- The two endpoints of `T (i, 0)`, as a map from the two-point discrete space:
`false ↦ 0` and `true ↦ 1/(i+1)`. -/
def endpointMap (i : ℕ) : TopCat.of Bool ⟶ T0 i :=
  TopCat.ofHom ⟨fun b ↦ bif b then rightEnd i else leftEnd i, continuous_of_discreteTopology⟩

lemma endpointMap_comp_f (i : ℕ) : endpointMap i ≫ f i = endpointMap i ≫ g i := by
  refine TopCat.ext fun b ↦ ?_
  cases b
  · exact (f_eq_g_iff i (leftEnd i)).2 (Or.inl rfl)
  · exact (f_eq_g_iff i (rightEnd i)).2 (Or.inr rfl)

/-- The two points of `lim_j T (i, j)`: the endpoints of `T (i, 0)`, where `f i` and `g i`
agree. -/
def limitPoint (i : ℕ) : TopCat.of Bool ⟶ limit (diagram.obj i) :=
  limit.lift (diagram.obj i) (Fork.ofι (endpointMap i) (endpointMap_comp_f i))

lemma limitPoint_comp_π₀ (i : ℕ) : limitPoint i ≫ π₀ i = endpointMap i :=
  limit.lift_π (Fork.ofι (endpointMap i) (endpointMap_comp_f i)) zero

/-- The map `lim_j T (i, j) → Bool` that records whether a point lies over the right
endpoint. It is continuous because `lim_j T (i, j)` is discrete. -/
def limitSide (i : ℕ) : limit (diagram.obj i) ⟶ TopCat.of Bool :=
  TopCat.ofHom ⟨fun y ↦ decide (0 < (π₀ i y : ℝ)),
    @continuous_of_discreteTopology _ _ (discreteTopology_limit_stage i) _ _ _⟩

lemma limitPoint_comp_limitSide (i : ℕ) :
    limitPoint i ≫ limitSide i = 𝟙 (TopCat.of Bool) := by
  refine TopCat.ext fun b ↦ ?_
  change decide (0 < (π₀ i (limitPoint i b) : ℝ)) = b
  rw [show π₀ i (limitPoint i b) = endpointMap i b from
    ConcreteCategory.congr_hom (limitPoint_comp_π₀ i) b]
  cases b
  · exact decide_eq_false (lt_irrefl (0 : ℝ))
  · exact decide_eq_true (r_pos i)

lemma limitSide_comp_limitPoint (i : ℕ) :
    limitSide i ≫ limitPoint i = 𝟙 (limit (diagram.obj i)) := by
  refine TopCat.ext fun y ↦ π₀_injective i ?_
  change π₀ i (limitPoint i (decide (0 < (π₀ i y : ℝ)))) = π₀ i y
  rw [show π₀ i (limitPoint i (decide (0 < (π₀ i y : ℝ)))) =
    endpointMap i (decide (0 < (π₀ i y : ℝ))) from
      ConcreteCategory.congr_hom (limitPoint_comp_π₀ i) _]
  rcases π₀_endpoint i y with hy | hy
  · rw [decide_eq_false (by rw [hy]; exact lt_irrefl (0 : ℝ))]
    exact Subtype.ext hy.symm
  · rw [decide_eq_true (by rw [hy]; exact r_pos i)]
    exact Subtype.ext hy.symm

/-- The source's statement that `lim_j T (i, j)` is a two-point discrete space (alg-d
`filtered.pdf`, 例 12): it is isomorphic to `Bool`, with `false` the point over `0` and `true`
the point over `1/(i+1)`. -/
def limitStageIsoBool (i : ℕ) : limit (diagram.obj i) ≅ TopCat.of Bool where
  hom := limitSide i
  inv := limitPoint i
  hom_inv_id := limitSide_comp_limitPoint i
  inv_hom_id := limitPoint_comp_limitSide i

lemma map_succ_comp_π₀ (i : ℕ) :
    (diagram ⋙ lim).map (homOfLE (Nat.le_add_right i 1)) ≫ π₀ (i + 1) = π₀ i ≫ h i := by
  change limMap (diagram.map (homOfLE (Nat.le_add_right i 1))) ≫
    limit.π (diagram.obj (i + 1)) zero = _
  rw [limMap_π, diagram_map_succ_app_zero]
  rfl

lemma map_succ_comp_limitSide (i : ℕ) :
    (diagram ⋙ lim).map (homOfLE (Nat.le_add_right i 1)) ≫ limitSide (i + 1) =
      limitSide i := by
  refine TopCat.ext fun y ↦ ?_
  change decide (0 <
    (π₀ (i + 1) ((diagram ⋙ lim).map (homOfLE (Nat.le_add_right i 1)) y) : ℝ)) =
      decide (0 < (π₀ i y : ℝ))
  rw [show π₀ (i + 1) ((diagram ⋙ lim).map (homOfLE (Nat.le_add_right i 1)) y) =
    hFun i (π₀ i y) from ConcreteCategory.congr_hom (map_succ_comp_π₀ i) y]
  exact decide_eq_decide.2 ⟨fun hx ↦ (lt_min_iff.1 hx).1, fun hx ↦ lt_min hx (r_pos _)⟩

lemma limitPoint_comp_map_succ (i : ℕ) :
    limitPoint i ≫ (diagram ⋙ lim).map (homOfLE (Nat.le_add_right i 1)) =
      limitPoint (i + 1) := by
  have h1 : (limitPoint i ≫ (diagram ⋙ lim).map (homOfLE (Nat.le_add_right i 1))) ≫
      limitSide (i + 1) = 𝟙 (TopCat.of Bool) := by
    rw [Category.assoc, map_succ_comp_limitSide, limitPoint_comp_limitSide]
  calc limitPoint i ≫ (diagram ⋙ lim).map (homOfLE (Nat.le_add_right i 1))
      = (limitPoint i ≫ (diagram ⋙ lim).map (homOfLE (Nat.le_add_right i 1))) ≫
          limitSide (i + 1) ≫ limitPoint (i + 1) := by
        rw [limitSide_comp_limitPoint]
        exact (Category.comp_id _).symm
    _ = limitPoint (i + 1) := by rw [← Category.assoc, h1, Category.id_comp]

/-- The cocone on `i ↦ lim_j T (i, j)` with apex the two-point discrete space `Bool`. -/
def boolCocone : Cocone (diagram ⋙ lim) where
  pt := TopCat.of Bool
  ι := NatTrans.ofSequence (F := diagram ⋙ lim)
    (G := (Functor.const ℕ).obj (TopCat.of Bool)) limitSide
    (fun i ↦ (map_succ_comp_limitSide i).trans (Category.comp_id _).symm)

lemma limitPoint_comp_ι (s : Cocone (diagram ⋙ lim)) (i : ℕ) :
    limitPoint i ≫ s.ι.app i = limitPoint 0 ≫ s.ι.app 0 := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [← ih, ← s.w (homOfLE (Nat.le_add_right i 1)), ← Category.assoc,
      limitPoint_comp_map_succ]

lemma eq_limitPoint_comp {Y : TopCat.{0}} (m : TopCat.of Bool ⟶ Y)
    (c : limit (diagram.obj 0) ⟶ Y) (hm : limitSide 0 ≫ m = c) : m = limitPoint 0 ≫ c := by
  rw [← hm, ← Category.assoc, limitPoint_comp_limitSide, Category.id_comp]

/-- The universal property behind the source's statement that `colim_i lim_j T (i, j)` is a
two-point discrete space: the transition maps match the two points of each `lim_j T (i, j)`,
so the cocone to `Bool` is a colimit cocone. -/
def isColimitBoolCocone : IsColimit boolCocone where
  desc s := limitPoint 0 ≫ s.ι.app 0
  fac s j := by
    change limitSide j ≫ limitPoint 0 ≫ s.ι.app 0 = s.ι.app j
    rw [← limitPoint_comp_ι s j, ← Category.assoc, limitSide_comp_limitPoint, Category.id_comp]
  uniq s m hm := eq_limitPoint_comp m (s.ι.app 0) (hm 0)

/-- The source's statement that `colim_i lim_j T (i, j)` is a two-point discrete space (alg-d
`filtered.pdf`, 例 12): it is isomorphic to `Bool`. -/
def colimLimIsoBool : colimit (diagram ⋙ lim) ≅ TopCat.of Bool :=
  colimit.isoColimitCocone ⟨boolCocone, isColimitBoolCocone⟩

/-- The isomorphism `colim_i lim_j T (i, j) ≅ Bool` records whether a point lies over a right
endpoint. -/
theorem ι_colimLimIsoBool_hom (i : ℕ) :
    colimit.ι (diagram ⋙ lim) i ≫ colimLimIsoBool.hom = limitSide i :=
  colimit.isoColimitCocone_ι_hom _ i

/-! ## Axiom audit -/

/-- info: 'ProjectEpisteme.AlgD.Filtered.TopExample.isEmpty_colimLim_iso_limColim' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ProjectEpisteme.AlgD.Filtered.TopExample.isEmpty_colimLim_iso_limColim

/-- info: 'ProjectEpisteme.AlgD.Filtered.TopExample.isOpen_sierpinski_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ProjectEpisteme.AlgD.Filtered.TopExample.isOpen_sierpinski_iff

/-- info: 'ProjectEpisteme.AlgD.Filtered.TopExample.colimPIsoSierpinski' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ProjectEpisteme.AlgD.Filtered.TopExample.colimPIsoSierpinski

/-- info: 'ProjectEpisteme.AlgD.Filtered.TopExample.ι_colimPIsoSierpinski_hom' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ProjectEpisteme.AlgD.Filtered.TopExample.ι_colimPIsoSierpinski_hom

/-- info: 'ProjectEpisteme.AlgD.Filtered.TopExample.colimQIsoSierpinski' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ProjectEpisteme.AlgD.Filtered.TopExample.colimQIsoSierpinski

/-- info: 'ProjectEpisteme.AlgD.Filtered.TopExample.ι_colimQIsoSierpinski_hom' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ProjectEpisteme.AlgD.Filtered.TopExample.ι_colimQIsoSierpinski_hom

/-- info: 'ProjectEpisteme.AlgD.Filtered.TopExample.map_left_eq_id_sierpinski' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ProjectEpisteme.AlgD.Filtered.TopExample.map_left_eq_id_sierpinski

/-- info: 'ProjectEpisteme.AlgD.Filtered.TopExample.map_right_eq_id_sierpinski' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ProjectEpisteme.AlgD.Filtered.TopExample.map_right_eq_id_sierpinski

/-- info: 'ProjectEpisteme.AlgD.Filtered.TopExample.limColimIsoSierpinski' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ProjectEpisteme.AlgD.Filtered.TopExample.limColimIsoSierpinski

/-- info: 'ProjectEpisteme.AlgD.Filtered.TopExample.limColimIsoSierpinski_hom' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ProjectEpisteme.AlgD.Filtered.TopExample.limColimIsoSierpinski_hom

/-- info: 'ProjectEpisteme.AlgD.Filtered.TopExample.limitStageIsoBool' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ProjectEpisteme.AlgD.Filtered.TopExample.limitStageIsoBool

/-- info: 'ProjectEpisteme.AlgD.Filtered.TopExample.colimLimIsoBool' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ProjectEpisteme.AlgD.Filtered.TopExample.colimLimIsoBool

/-- info: 'ProjectEpisteme.AlgD.Filtered.TopExample.ι_colimLimIsoBool_hom' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ProjectEpisteme.AlgD.Filtered.TopExample.ι_colimLimIsoBool_hom

end ProjectEpisteme.AlgD.Filtered.TopExample
