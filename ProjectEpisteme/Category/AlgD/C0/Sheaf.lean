/-
Copyright (c) 2026 Masahiko G. Yamada. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.CategoryTheory.Limits.Types.Equalizers
public import Mathlib.Geometry.Manifold.Sheaf.Smooth
public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Topology.Sheaves.LocalPredicate
public import Mathlib.Topology.Sheaves.SheafCondition.UniqueGluing

/-!
# alg-d, Chapter 0: 例：位相空間上の層 (Example: sheaves on a topological space)

Source: alg-d, 「全ての概念はKan拡張である」, Chapter 0, `sheaf.pdf`
(<https://alg-d.com/math/kan_extension/sheaf.pdf>), printed date 2026-08-16,
SHA-256 `83e9658eedafb2f5414a3f0e9786d71e20a07f2889df1cc92f59eb9b831d3a73`,
retrieved 2026-11-26. Ledger: `docs/ledger/algd/C0-SHEAF.md`.

## Conventions

* A space is `X : TopCat.{u}`, and `O_X` is `Opens X`, regarded as a category through its order.
  The morphism `U → V` for `U ⊂ V` is `homOfLE`.
* A presheaf in the source's first definition is a family of sets with restriction maps
  (`PresheafData`); 「つまり」 it is the same as a functor `O_X^op → Set`, mathlib's
  `TopCat.Presheaf (Type w) X`.
* An open cover `U = ⋃ Vᵢ` is a family `V : ι → Opens X` with `U = ⨆ i, V i`; the index set is a
  type in the universe `u` of `X`, which loses nothing, since a cover can be indexed by the set of
  its members.
* The source's sheaf condition (`IsSheafOf`) is proved equivalent to mathlib's `IsSheaf`.
* The continuous real-valued functions (例 1, 例 5) are on a space `X : TopCat.{u}` in any
  universe `u`. Their sections `C(U, ℝ)` are in `Type u`, the universe of the index types of the
  covers, so `ℝ : Type` needs no universe lift. The sheaf condition comes from mathlib's sheaf of
  functions satisfying a local predicate (`TopCat.subpresheafToTypes.isSheaf`), since
  `TopCat.sheafToTop` needs the target in the universe of `X`.
* The smooth real-valued functions (例 3, 例 5) are on a manifold `M : Type`, because mathlib's
  `smoothSheaf` takes the manifold and the target `ℝ` in one universe. The model spaces `E` and
  `H` are in any universes.
-/

@[expose] public section

namespace ProjectEpisteme.AlgD.TopSheaf

open CategoryTheory Limits Opposite TopologicalSpace TopCat

open scoped Manifold ContDiff

universe w v u

/-! ## 1. Presheaves -/

/-- `ALGD-C0-SHEAF-D01` (定義, pp.1–2).
A presheaf `⟨P, ρ⟩` on a space `X`: a set `P(U)` for each open `U`, and maps
`ρ_{UV} : P(V) → P(U)` for `U ⊂ V`, with (1) `ρ_{UV} ∘ ρ_{VW} = ρ_{UW}` for `U ⊂ V ⊂ W` and
(2) `ρ_{UU} = id`. -/
structure PresheafData (X : TopCat.{u}) where
  /-- The set `P(U)` of sections over `U`. -/
  P : Opens X → Type w
  /-- The restriction map `ρ_{UV} : P(V) → P(U)` for `U ⊂ V`. -/
  ρ : ∀ {U V : Opens X}, U ≤ V → P V → P U
  /-- Condition (1). -/
  ρ_comp : ∀ {U V W : Opens X} (h₁ : U ≤ V) (h₂ : V ≤ W) (s : P W),
    ρ h₁ (ρ h₂ s) = ρ (h₁.trans h₂) s
  /-- Condition (2). -/
  ρ_id : ∀ (U : Opens X) (s : P U), ρ (le_refl U) s = s

variable {X : TopCat.{u}}

/-- `ALGD-C0-SHEAF-01` (例 1, p.2).
`P(U) = {f : U → ℝ continuous}` with `ρ_{UV}(f) = f|_U` is a presheaf. -/
def continuousPresheaf (X : TopCat.{u}) : PresheafData.{u} X where
  P U := C(U, ℝ)
  ρ h f := f.comp ⟨Set.inclusion h, continuous_inclusion h⟩
  ρ_comp _ _ _ := rfl
  ρ_id _ _ := rfl

/-- `ALGD-C0-SHEAF-02` (例 2, p.2).
`P(U) = {f : U → ℝ constant}` with the same restriction maps is a presheaf. -/
def constantPresheaf (X : TopCat.{u}) : PresheafData.{u} X where
  P U := {f : U → ℝ // ∃ c, ∀ x, f x = c}
  ρ h f := ⟨f.1 ∘ Set.inclusion h, f.2.imp fun _ hc _ ↦ hc _⟩
  ρ_comp _ _ _ := rfl
  ρ_id _ _ := rfl

/-- `ALGD-C0-SHEAF-04` (例 4, p.2).
For a fixed open `U₀`, `P(U) = 1` if `U ⊂ U₀` and `P(U) = ∅` otherwise, with the unique maps
(`id_1`, the inclusion `∅ → 1`, `id_∅`) as restrictions, is a presheaf. -/
def belowPresheaf (U₀ : Opens X) : PresheafData.{w} X where
  P U := ULift.{w} (PLift (U ≤ U₀))
  ρ h s := ⟨⟨h.trans s.1.1⟩⟩
  ρ_comp _ _ _ := rfl
  ρ_id _ _ := rfl

/-- The sets of `belowPresheaf U₀` are `1` or `∅`, as in the source. -/
theorem belowPresheaf_P (U₀ U : Opens X) :
    (U ≤ U₀ → Nonempty (Unique ((belowPresheaf.{w} U₀).P U))) ∧
      (¬ U ≤ U₀ → IsEmpty ((belowPresheaf.{w} U₀).P U)) :=
  ⟨fun h ↦ ⟨⟨⟨⟨⟨h⟩⟩⟩, fun _ ↦ rfl⟩⟩, fun h ↦ ⟨fun s ↦ h s.1.1⟩⟩

/-- `ALGD-C0-SHEAF-D03` (定義, p.3).
A presheaf on a category `C` is a functor `C^op → Set`. -/
abbrev PresheafOn (C : Type u) [Category.{v} C] : Type (max u v (w + 1)) :=
  Cᵒᵖ ⥤ Type w

namespace PresheafData

/-- A presheaf `⟨P, ρ⟩` as a functor `O_X^op → Set`, with `P(f_{VU}) = ρ_{UV}`. -/
def toFunctor (P : PresheafData.{w} X) : (Opens X)ᵒᵖ ⥤ Type w where
  obj U := P.P U.unop
  map f := TypeCat.ofHom (P.ρ (leOfHom f.unop))
  map_id U := by
    ext s
    exact P.ρ_id U.unop s
  map_comp f g := by
    ext s
    exact (P.ρ_comp (leOfHom g.unop) (leOfHom f.unop) s).symm

/-- A functor `O_X^op → Set` as a presheaf, with `ρ_{UV} = P(f_{VU})`. -/
def ofFunctor (F : (Opens X)ᵒᵖ ⥤ Type w) : PresheafData.{w} X where
  P U := F.obj (op U)
  ρ h := F.map (homOfLE h).op
  ρ_comp h₁ h₂ s := (congrArg (fun φ ↦ φ s) (F.map_comp (homOfLE h₂).op (homOfLE h₁).op)).symm
  ρ_id U s := congrArg (fun φ ↦ φ s) (F.map_id (op U))

end PresheafData

/-- `ALGD-C0-SHEAF-R01` (prose after 例 4, p.2).
`O_X` ordered by inclusion is a category with a unique morphism `U → V` exactly when `U ⊂ V`.
A presheaf `⟨P, ρ⟩` defines a functor `O_X^op → Set` by `P(f_{VU}) = ρ_{UV}`, a functor defines a
presheaf by `ρ_{UV} = P(f_{VU})`, and the two constructions are mutually inverse. -/
theorem presheafData_functor :
    (∀ U V : Opens X, (Nonempty (U ⟶ V) ↔ U ≤ V) ∧ Subsingleton (U ⟶ V)) ∧
      (∀ P : PresheafData.{w} X, PresheafData.ofFunctor P.toFunctor = P) ∧
      ∀ F : (Opens X)ᵒᵖ ⥤ Type w, (PresheafData.ofFunctor F).toFunctor = F := by
  refine ⟨fun U V ↦ ⟨⟨fun ⟨f⟩ ↦ leOfHom f, fun h ↦ ⟨homOfLE h⟩⟩, inferInstance⟩,
    fun P ↦ rfl, fun F ↦ rfl⟩

/-- `ALGD-C0-SHEAF-03` (例 3, p.2).
For a smooth (`C^∞`) manifold `M`, `P(U) = {f : U → ℝ smooth}` with restriction of functions is a
presheaf on `M`: mathlib's sheaf of smooth functions, whose sections over `U` are exactly the
smooth maps `U → ℝ` and whose restriction maps are restrictions. -/
theorem smooth_presheaf {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*}
    [TopologicalSpace H] (I : ModelWithCorners ℝ E H) (M : Type) [TopologicalSpace M]
    [ChartedSpace H M] :
    (∀ U : (Opens (TopCat.of M))ᵒᵖ,
      (smoothSheaf I 𝓘(ℝ) M ℝ).presheaf.obj U = ContMDiffMap I 𝓘(ℝ) (unop U : Opens M) ℝ ∞) ∧
      ∀ {U V : (Opens (TopCat.of M))ᵒᵖ} (i : U ⟶ V) (f : (smoothSheaf I 𝓘(ℝ) M ℝ).presheaf.obj U)
        (x : (unop V : Opens M)),
        ((smoothSheaf I 𝓘(ℝ) M ℝ).presheaf.map i f) x = f ⟨x.1, leOfHom i.unop x.2⟩ :=
  ⟨fun _ ↦ rfl, fun _ _ _ ↦ rfl⟩

/-! ## 2. Sheaves -/

/-- `ALGD-C0-SHEAF-D04` (定義, p.3).
A presheaf `P : O_X^op → Set` is a sheaf when for every open cover `U = ⋃ Vᵢ`: (1) sections
`f, g ∈ P(U)` with `f|_{Vᵢ} = g|_{Vᵢ}` for all `i` are equal; (2) a family `fᵢ ∈ P(Vᵢ)` with
`fᵢ|_{Vᵢ ∩ Vⱼ} = fⱼ|_{Vᵢ ∩ Vⱼ}` for all `i, j` has an `f ∈ P(U)` with `f|_{Vᵢ} = fᵢ`. -/
def IsSheafOf (F : (Opens X)ᵒᵖ ⥤ Type w) : Prop :=
  ∀ ⦃ι : Type u⦄ (V : ι → Opens X),
    (∀ f g : F.obj (op (iSup V)),
      (∀ i, F.map (homOfLE (le_iSup V i)).op f = F.map (homOfLE (le_iSup V i)).op g) → f = g) ∧
    ∀ s : ∀ i, F.obj (op (V i)),
      (∀ i j, F.map (homOfLE inf_le_left : V i ⊓ V j ⟶ V i).op (s i) =
        F.map (homOfLE inf_le_right : V i ⊓ V j ⟶ V j).op (s j)) →
      ∃ f : F.obj (op (iSup V)), ∀ i, F.map (homOfLE (le_iSup V i)).op f = s i

/-- The source's sheaf condition is mathlib's `TopCat.Presheaf.IsSheaf`. -/
theorem isSheafOf_iff (F : (Opens X)ᵒᵖ ⥤ Type w) :
    IsSheafOf F ↔ TopCat.Presheaf.IsSheaf (X := X) F := by
  rw [TopCat.Presheaf.isSheaf_iff_isSheafUniqueGluing_types]
  constructor
  · intro h ι V s hs
    obtain ⟨f, hf⟩ := (h V).2 s hs
    exact ⟨f, hf, fun g hg ↦ (h V).1 g f fun i ↦ (hg i).trans (hf i).symm⟩
  · intro h ι V
    refine ⟨fun f g hfg ↦ ?_, fun s hs ↦ ?_⟩
    · obtain ⟨_, -, huniq⟩ := h V (fun i ↦ F.map (homOfLE (le_iSup V i)).op g) fun i j ↦ by
        simp only [← ConcreteCategory.comp_apply, ← F.map_comp]
        rfl
      exact (huniq f hfg).trans (huniq g fun _ ↦ rfl).symm
    · obtain ⟨f, hf, -⟩ := h V s hs
      exact ⟨f, hf⟩

/-- The presheaf of continuous functions (例 1) on a space `X` in any universe `u` is a sheaf. Its
sections `C(U, ℝ)` are in `Type u`, and it is isomorphic to mathlib's sheaf of the functions
`U → ℝ` satisfying the local predicate of continuity. This is the continuous-function assertion of
`continuous_smooth_isSheaf`, without the universe levels of the smooth assertion. -/
theorem continuousPresheaf_isSheafOf (X : TopCat.{u}) :
    IsSheafOf (continuousPresheaf X).toFunctor := by
  rw [isSheafOf_iff]
  refine TopCat.Presheaf.isSheaf_of_iso ?_ (subpresheafToTypes.isSheaf (continuousLocal X ℝ))
  exact NatIso.ofComponents fun U ↦
    { hom := TypeCat.ofHom fun f ↦ ⟨f.1, f.2⟩
      inv := TypeCat.ofHom fun f : C((unop U : Opens X), ℝ) ↦ ⟨f, f.continuous⟩ }

/-- `ALGD-C0-SHEAF-05` (例 5, p.3).
The presheaf of continuous functions (例 1) is a sheaf: locally equal functions are equal, and
local functions agreeing on overlaps glue. The presheaf of smooth functions (例 3) is a sheaf as
well. The space `X` of the continuous functions is in any universe; the manifold `M` of the smooth
functions is in `Type`. -/
theorem continuous_smooth_isSheaf :
    (∀ X : TopCat.{u}, IsSheafOf (continuousPresheaf X).toFunctor) ∧
      ∀ {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
        (I : ModelWithCorners ℝ E H) (M : Type) [TopologicalSpace M] [ChartedSpace H M],
        IsSheafOf (smoothSheaf I 𝓘(ℝ) M ℝ).presheaf :=
  ⟨continuousPresheaf_isSheafOf, fun I M _ _ ↦ (isSheafOf_iff _).2 (smoothSheaf I 𝓘(ℝ) M ℝ).2⟩

/-- The continuous-function assertion of `continuous_smooth_isSheaf` applies to a space in any
universe `u`. The two remaining universe levels of the theorem are those of `E` and `H` in the
smooth assertion, which this conjunct does not use. -/
example (X : TopCat.{u}) : IsSheafOf (continuousPresheaf X).toFunctor :=
  continuous_smooth_isSheaf.{u, 0, 0}.1 X

/-- `ALGD-C0-SHEAF-06` (例 6, pp.3–4).
The presheaf of constant functions (例 2) need not be a sheaf: if `X` has disjoint nonempty open
sets `U` and `V`, constants with different values on `U` and `V` agree on `U ∩ V = ∅` but do not
glue to a constant function on `U ∪ V`. -/
theorem constantPresheaf_not_isSheaf (U V : Opens X) (hU : (U : Set X).Nonempty)
    (hV : (V : Set X).Nonempty) (hUV : U ⊓ V = ⊥) :
    ¬ IsSheafOf (constantPresheaf X).toFunctor := by
  intro h
  let W : ULift.{u} Bool → Opens X := fun b ↦ cond b.down V U
  let s : ∀ b, (constantPresheaf X).P (W b) := fun b ↦ ⟨fun _ ↦ cond b.down 1 0, _, fun _ ↦ rfl⟩
  have hdisj : ∀ x : X, x ∈ U → x ∉ V := fun x hxU hxV ↦ by
    have : x ∈ (U ⊓ V : Opens X) := ⟨hxU, hxV⟩
    rw [hUV] at this
    exact this
  obtain ⟨f, hf⟩ := (h W).2 s fun i j ↦ by
    apply Subtype.ext
    funext ⟨x, hxi, hxj⟩
    rcases i with ⟨_ | _⟩ <;> rcases j with ⟨_ | _⟩
    · rfl
    · exact (hdisj x hxi hxj).elim
    · exact (hdisj x hxj hxi).elim
    · rfl
  obtain ⟨c, hc⟩ := f.2
  obtain ⟨x, hx⟩ := hU
  obtain ⟨y, hy⟩ := hV
  have h₀ : c = 0 := (hc _).symm.trans (congrArg (fun g ↦ g.1 ⟨x, hx⟩) (hf ⟨false⟩))
  have h₁ : c = 1 := (hc _).symm.trans (congrArg (fun g ↦ g.1 ⟨y, hy⟩) (hf ⟨true⟩))
  rw [h₀] at h₁
  exact zero_ne_one h₁

section Equalizer

variable (F : (Opens X)ᵒᵖ ⥤ Type w) {ι : Type w} (V : ι → Opens X)

/-- The map `e : P(U) → ∏ᵢ P(Vᵢ)`, `e(f) = ⟨f|_{Vᵢ}⟩ᵢ`, of diagram (7). -/
def restrictProd : F.obj (op (iSup V)) ⟶ ∀ i, F.obj (op (V i)) :=
  TypeCat.ofHom fun f i ↦ F.map (homOfLE (le_iSup V i)).op f

/-- The map `p : ∏ᵢ P(Vᵢ) → ∏_{i,j} P(Vᵢ ∩ Vⱼ)`, `p⟨fᵢ⟩ = ⟨fᵢ|_{Vᵢ ∩ Vⱼ}⟩`. -/
def restrictLeft : (∀ i, F.obj (op (V i))) ⟶ ∀ ij : ι × ι, F.obj (op (V ij.1 ⊓ V ij.2)) :=
  TypeCat.ofHom fun s ij ↦ F.map (homOfLE inf_le_left : V ij.1 ⊓ V ij.2 ⟶ V ij.1).op (s ij.1)

/-- The map `q : ∏ᵢ P(Vᵢ) → ∏_{i,j} P(Vᵢ ∩ Vⱼ)`, `q⟨fᵢ⟩ = ⟨fⱼ|_{Vᵢ ∩ Vⱼ}⟩`. -/
def restrictRight : (∀ i, F.obj (op (V i))) ⟶ ∀ ij : ι × ι, F.obj (op (V ij.1 ⊓ V ij.2)) :=
  TypeCat.ofHom fun s ij ↦ F.map (homOfLE inf_le_right : V ij.1 ⊓ V ij.2 ⟶ V ij.2).op (s ij.2)

/-- `ALGD-C0-SHEAF-07` (図式 (7), p.5).
Diagram (7): `e : P(U) → ∏ᵢ P(Vᵢ)` given by the restrictions, and `p, q : ∏ᵢ P(Vᵢ) → ∏_{i,j}
P(Vᵢ ∩ Vⱼ)` given by restricting the `i`-th and the `j`-th component; `p ∘ e = q ∘ e`. -/
theorem diagram_seven :
    (∀ f i, restrictProd F V f i = F.map (homOfLE (le_iSup V i)).op f) ∧
      (∀ s (ij : ι × ι), restrictLeft F V s ij =
        F.map (homOfLE inf_le_left : V ij.1 ⊓ V ij.2 ⟶ V ij.1).op (s ij.1)) ∧
      (∀ s (ij : ι × ι), restrictRight F V s ij =
        F.map (homOfLE inf_le_right : V ij.1 ⊓ V ij.2 ⟶ V ij.2).op (s ij.2)) ∧
      restrictProd F V ≫ restrictLeft F V = restrictProd F V ≫ restrictRight F V := by
  refine ⟨fun _ _ ↦ rfl, fun _ _ ↦ rfl, fun _ _ ↦ rfl, ?_⟩
  ext f ij
  change (F.map _ ≫ F.map _) f = (F.map _ ≫ F.map _) f
  rw [← F.map_comp, ← F.map_comp]
  rfl

/-- `ALGD-C0-SHEAF-08` (命題 8, p.5).
For an open cover `U = ⋃ Vᵢ`, conditions (1) and (2) of the sheaf definition hold for this cover if
and only if diagram (7) is an equalizer in `Set`. -/
theorem sheaf_conditions_iff_equalizer :
    ((∀ f g : F.obj (op (iSup V)),
      (∀ i, F.map (homOfLE (le_iSup V i)).op f = F.map (homOfLE (le_iSup V i)).op g) → f = g) ∧
      ∀ s : ∀ i, F.obj (op (V i)),
        (∀ i j, F.map (homOfLE inf_le_left : V i ⊓ V j ⟶ V i).op (s i) =
          F.map (homOfLE inf_le_right : V i ⊓ V j ⟶ V j).op (s j)) →
        ∃ f : F.obj (op (iSup V)), ∀ i, F.map (homOfLE (le_iSup V i)).op f = s i) ↔
      Nonempty (IsLimit (Fork.ofι (restrictProd F V) (diagram_seven F V).2.2.2)) := by
  rw [Types.type_equalizer_iff_unique]
  have hpq : ∀ s : ∀ i, F.obj (op (V i)), restrictLeft F V s = restrictRight F V s ↔
      ∀ i j, F.map (homOfLE inf_le_left : V i ⊓ V j ⟶ V i).op (s i) =
        F.map (homOfLE inf_le_right : V i ⊓ V j ⟶ V j).op (s j) :=
    fun s ↦ ⟨fun h i j ↦ congrFun h (i, j), fun h ↦ funext fun ij ↦ h ij.1 ij.2⟩
  constructor
  · rintro ⟨h₁, h₂⟩ s hs
    obtain ⟨f, hf⟩ := h₂ s ((hpq s).1 hs)
    exact ⟨f, funext hf, fun g hg ↦ h₁ g f fun i ↦ (congrFun hg i).trans (hf i).symm⟩
  · intro h
    refine ⟨fun f g hfg ↦ ?_, fun s hs ↦ ?_⟩
    · obtain ⟨_, -, huniq⟩ := h (restrictProd F V g)
        (show restrictLeft F V (restrictProd F V g) = restrictRight F V (restrictProd F V g) from
          congrArg (fun φ : F.obj (op (iSup V)) ⟶ _ ↦ φ g) (diagram_seven F V).2.2.2)
      exact (huniq f (funext hfg)).trans (huniq g rfl).symm
    · obtain ⟨f, hf, -⟩ := h s ((hpq s).2 hs)
      exact ⟨f, congrFun hf⟩

end Equalizer

/-! ## Axiom audit

Each verified declaration must depend only on Lean's standard axioms. The expected
output is pinned with `#guard_msgs`, so `lake build` fails if it changes. -/

/-- info: 'ProjectEpisteme.AlgD.TopSheaf.PresheafData' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms PresheafData

/-- info: 'ProjectEpisteme.AlgD.TopSheaf.continuousPresheaf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms continuousPresheaf

/-- info: 'ProjectEpisteme.AlgD.TopSheaf.constantPresheaf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms constantPresheaf

/-- info: 'ProjectEpisteme.AlgD.TopSheaf.belowPresheaf' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms belowPresheaf

/-- info: 'ProjectEpisteme.AlgD.TopSheaf.PresheafOn' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms PresheafOn

/-- info: 'ProjectEpisteme.AlgD.TopSheaf.presheafData_functor' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms presheafData_functor

/-- info: 'ProjectEpisteme.AlgD.TopSheaf.smooth_presheaf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms smooth_presheaf

/-- info: 'ProjectEpisteme.AlgD.TopSheaf.IsSheafOf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms IsSheafOf

/-- info: 'ProjectEpisteme.AlgD.TopSheaf.continuousPresheaf_isSheafOf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms continuousPresheaf_isSheafOf

/-- info: 'ProjectEpisteme.AlgD.TopSheaf.continuous_smooth_isSheaf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms continuous_smooth_isSheaf

/-- info: 'ProjectEpisteme.AlgD.TopSheaf.constantPresheaf_not_isSheaf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms constantPresheaf_not_isSheaf

/-- info: 'ProjectEpisteme.AlgD.TopSheaf.diagram_seven' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms diagram_seven

/-- info: 'ProjectEpisteme.AlgD.TopSheaf.sheaf_conditions_iff_equalizer' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms sheaf_conditions_iff_equalizer

/-- info: 'ProjectEpisteme.AlgD.TopSheaf.isSheafOf_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms isSheafOf_iff

/-- info: 'ProjectEpisteme.AlgD.TopSheaf.belowPresheaf_P' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms belowPresheaf_P

end ProjectEpisteme.AlgD.TopSheaf
