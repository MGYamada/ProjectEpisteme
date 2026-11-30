/-
Copyright (c) 2026 Masahiko G. Yamada. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.CategoryTheory.Yoneda

/-!
# alg-d, Chapter 1: 米田の補題 (The Yoneda lemma)

Source: alg-d, 「全ての概念はKan拡張である」, Chapter 1, `yoneda.pdf`
(<https://alg-d.com/math/kan_extension/yoneda.pdf>), printed date 2026-05-14,
SHA-256 `277839b95dbff53e75197c012d304eea500f6944ca34786dbf3951937f10f586`,
retrieved 2026-11-26. Ledger: `docs/ledger/algd/C1-YONEDA.md`.

This is the source layer of the Category track. A declaration whose docstring starts with
a source ID states that item of the PDF in the source's own formulation and proves it from
mathlib. The other declarations are comparisons that a ledger row names after its leading
declaration: the unbundled form of 命題 9 and the bundled forms of 定理 10 and 定理 11.

## Conventions

* alg-d writes `C` for a locally small category. Here `C : Type u` with
  `[Category.{v} C]`, and `Set` is `Type v`.
* alg-d's `Hom_C(a, −)` is `coyoneda.obj (op a)`, and `Hom_C(−, a)` is `yoneda.obj a`. The
  two-variable `Hom_C : C^op × C → Set` is `Functor.hom C`. For `f : a' → a` and `g : b → b'`,
  the morphism `(f, g)` of `C^op × C` is `Prod.mkHom f.op g : (op a, b) ⟶ (op a', b')`.
* alg-d's `Ĉ = Set^{C^op}` is `Cᵒᵖ ⥤ Type v`, and `y` is `CategoryTheory.yoneda`.
  `Ĉ` is not locally small in general: its hom-types live in `Type (max u v)`. The functors
  `Hom_Ĉ(y(−), P)` and `Hom_Ĉ(y(a), −)` of 定理 10 and 定理 11 therefore take values in
  `Type (max u v)`, and the natural isomorphisms compare them with `P` and `ev_a` followed by
  `uliftFunctor.{u}`.
* alg-d composes as `g ∘ f`; mathlib writes `f ≫ g`. In particular the source's
  `θ ∘ y(f)` is `yoneda.map f ≫ θ`, and `σ ∘ θ` is `θ ≫ σ`.
* The bijection `φ_{a,P}(θ) = θ_a(id_a)` constructed in the proof of 定理 1 is
  mathlib's `CategoryTheory.yonedaEquiv` (definitionally, see `yonedaEquiv_apply`).
* A natural isomorphism in the source ("自然同型") is an isomorphism in the functor
  category; mathlib's `NatIso.isIso_iff_isIso_app` relates it to componentwise
  isomorphisms.
-/

@[expose] public section

namespace ProjectEpisteme.AlgD.Yoneda

open CategoryTheory Opposite

universe w v u

variable {C : Type u} [Category.{v} C]

/-- `ALGD-C1-YONEDA-D01`, `ALGD-SUP-KANSHORT-D08` (prose, p.1; restated as
`kan_extension_short.pdf` prose, §3, p.8).
For a fixed object `a`, the hom functor `Hom_C(a, −) : C → Set` sends `b` to `Hom_C(a, b)` and
`g : b → b'` to the map `g ∘ − : Hom_C(a, b) → Hom_C(a, b')`, `h ↦ g ∘ h`.

It is mathlib's `coyoneda.obj (op a) : C ⥤ Type v`, and `g ∘ h` is `h ≫ g`. Both equations
hold by definition. -/
theorem homFunctor_obj_map (a : C) :
    (∀ b : C, (coyoneda.obj (op a)).obj b = (a ⟶ b)) ∧
      ∀ {b b' : C} (g : b ⟶ b') (h : a ⟶ b), (coyoneda.obj (op a)).map g h = h ≫ g :=
  ⟨fun _ ↦ rfl, fun _ _ ↦ rfl⟩

/-- `ALGD-C1-YONEDA-R01`, `ALGD-SUP-KANSHORT-R01` (prose box, p.1; restated as
`kan_extension_short.pdf` proof box, §3, p.8).
`F := Hom_C(a, −)` is a functor: `F(id_b) = id_{F b}` for every `b`, and
`F(g' ∘ g) = F g' ∘ F g` for `g : b → b'` and `g' : b' → b''`.

`g' ∘ g` is `g ≫ g'`, and `F g' ∘ F g` is `F.map g ≫ F.map g'`. mathlib's `coyoneda` carries
both laws in its `Functor` structure. The proof here is the source's: evaluate at `h : a → b`
and use `id_b ∘ h = h` and the associativity of composition in `C`. -/
theorem homFunctor_map_id_comp (a : C) :
    (∀ b : C, (coyoneda.obj (op a)).map (𝟙 b) = 𝟙 ((coyoneda.obj (op a)).obj b)) ∧
      ∀ {b b' b'' : C} (g : b ⟶ b') (g' : b' ⟶ b''),
        (coyoneda.obj (op a)).map (g ≫ g') =
          (coyoneda.obj (op a)).map g ≫ (coyoneda.obj (op a)).map g' := by
  refine ⟨fun b ↦ ?_, fun g g' ↦ ?_⟩
  · ext (h : a ⟶ b)
    exact Category.comp_id h
  · ext (h : a ⟶ _)
    exact (Category.assoc h g g').symm

variable (C) in
/-- `ALGD-C1-YONEDA-D03` (prose, p.2).
The two-variable hom functor `Hom_C : C^op × C → Set` sends `(a, b)` to `Hom_C(a, b)`, and for
`f : a' → a` and `g : b → b'` the map `Hom_C(f, g) : Hom_C(a, b) → Hom_C(a', b')` is
`h ↦ g ∘ h ∘ f`.

It is mathlib's `Functor.hom C : Cᵒᵖ × C ⥤ Type v`. The pair `(f, g)` is the morphism
`Prod.mkHom f.op g : (op a, b) ⟶ (op a', b')` of `Cᵒᵖ × C`, and `g ∘ h ∘ f` is `f ≫ h ≫ g`.
Both equations hold by definition. -/
theorem homBifunctor_obj_map :
    (∀ a b : C, (Functor.hom C).obj (op a, b) = (a ⟶ b)) ∧
      ∀ {a a' b b' : C} (f : a' ⟶ a) (g : b ⟶ b') (h : a ⟶ b),
        (Functor.hom C).map (Prod.mkHom f.op g) h = f ≫ h ≫ g :=
  ⟨fun _ _ ↦ rfl, fun _ _ _ ↦ rfl⟩

variable (C) in
/-- `ALGD-C1-YONEDA-R02` (prose, p.2).
`Hom_C : C^op × C → Set` is a functor: `Hom_C(id_a, id_b)` is the identity of `Hom_C(a, b)`,
and for `f : a' → a`, `f' : a'' → a'`, `g : b → b'` and `g' : b' → b''`,
`Hom_C(f ∘ f', g' ∘ g) = Hom_C(f', g') ∘ Hom_C(f, g)`.

The source leaves the proof to the reader. In `Cᵒᵖ × C` the pair `(f, g)` followed by
`(f', g')` is `((f' ≫ f).op, g ≫ g')`: two successive arrows in the first variable compose in
the opposite order in `C`. This is the first part of the composition law below. Both laws are
proved at an arbitrary `h : a → b` from the unit laws and the associativity of `C`; mathlib's
`Functor.hom` also carries them in its `Functor` structure. -/
theorem homBifunctor_map_id_comp :
    (∀ a b : C, (Functor.hom C).map (𝟙 (op a, b)) = 𝟙 ((Functor.hom C).obj (op a, b))) ∧
      ∀ {a a' a'' b b' b'' : C} (f : a' ⟶ a) (f' : a'' ⟶ a') (g : b ⟶ b') (g' : b' ⟶ b''),
        Prod.mkHom f.op g ≫ Prod.mkHom f'.op g' = Prod.mkHom (f' ≫ f).op (g ≫ g') ∧
          (Functor.hom C).map (Prod.mkHom (f' ≫ f).op (g ≫ g')) =
            (Functor.hom C).map (Prod.mkHom f.op g) ≫
              (Functor.hom C).map (Prod.mkHom f'.op g') := by
  refine ⟨fun a b ↦ ?_, fun f f' g g' ↦ ⟨rfl, ?_⟩⟩
  · ext (h : a ⟶ b)
    change 𝟙 a ≫ h ≫ 𝟙 b = h
    rw [Category.comp_id, Category.id_comp]
  · ext (h : _ ⟶ _)
    change (f' ≫ f) ≫ h ≫ g ≫ g' = f' ≫ (f ≫ h ≫ g) ≫ g'
    simp only [Category.assoc]

/-- `ALGD-C1-YONEDA-01`, `ALGD-SUP-KANSHORT-03` (定理 1, 米田の補題, p.2; restated as
`kan_extension_short.pdf` 定理 3, p.9).
For an object `a` and a presheaf `P : Cᵒᵖ ⥤ Type v`, the map
`Hom_Ĉ(y(a), P) → P(a)`, `θ ↦ θ_a(id_a)`, is a bijection. -/
theorem yoneda_bijective (a : C) (P : Cᵒᵖ ⥤ Type v) :
    Function.Bijective (fun θ : yoneda.obj a ⟶ P ↦ θ.app (op a) (𝟙 a)) :=
  yonedaEquiv.bijective

/-- `ALGD-C1-YONEDA-R03` (prose, p.4).
Dually, for an object `a` and a functor `P : C → Set`, `Hom_{Set^C}(Hom_C(a, −), P) ≅ P(a)`:
the map `θ ↦ θ_a(id_a)` is a bijection, and its inverse sends `x ∈ P(a)` to the natural
transformation with components `h ↦ P h (x)` for `h : a → b`.

The source obtains this from 定理 1 by taking `C^op` for `C` and does not write the maps out.
They are the duals of `φ` and `ψ` in the proof of 定理 1, and the two directions of mathlib's
`coyonedaEquiv`. `P` takes values in `Type v`, the universe of the hom-sets of `C`, and no
universe lift is needed. -/
theorem coyoneda_bijective (a : C) (P : C ⥤ Type v) :
    Function.Bijective (fun θ : coyoneda.obj (op a) ⟶ P ↦ θ.app a (𝟙 a)) ∧
      ∃ ψ : P.obj a → (coyoneda.obj (op a) ⟶ P),
        (∀ (x : P.obj a) {b : C} (h : a ⟶ b), (ψ x).app b h = P.map h x) ∧
          Function.LeftInverse ψ (fun θ : coyoneda.obj (op a) ⟶ P ↦ θ.app a (𝟙 a)) ∧
          Function.RightInverse ψ (fun θ : coyoneda.obj (op a) ⟶ P ↦ θ.app a (𝟙 a)) :=
  ⟨coyonedaEquiv.bijective, coyonedaEquiv.symm, fun _ _ _ ↦ rfl, coyonedaEquiv.left_inv,
    coyonedaEquiv.right_inv⟩

/-- `ALGD-C1-YONEDA-02` (系 2, p.4).
The Yoneda embedding `y : C → Ĉ` is fully faithful: for all `a b : C`, the map
`Hom_C(a, b) → Hom_Ĉ(y(a), y(b))` is a bijection. -/
theorem yoneda_map_bijective (a b : C) :
    Function.Bijective (yoneda.map : (a ⟶ b) → (yoneda.obj a ⟶ yoneda.obj b)) :=
  Yoneda.fullyFaithful.map_bijective a b

/-- `ALGD-C1-YONEDA-03` (displayed equivalence (3), p.5).
Let `θ : y(a) ⇒ y(b)` and let `f : a → b` be the morphism corresponding to `θ`
under the Yoneda lemma. Then `θ` is a natural isomorphism if and only if `f` is
an isomorphism. -/
theorem isIso_iff_isIso_yonedaEquiv {a b : C} (θ : yoneda.obj a ⟶ yoneda.obj b) :
    IsIso θ ↔ IsIso (yonedaEquiv θ : a ⟶ b) := by
  have h : yoneda.map (yonedaEquiv θ : a ⟶ b) = θ := Yoneda.fullyFaithful.map_preimage θ
  conv_lhs => rw [← h]
  exact (isIso_iff_of_reflects_iso _ yoneda)

/-- `ALGD-C1-YONEDA-04`, `ALGD-SUP-KANSHORT-04` (系 4, p.5; restated as `kan_extension_short.pdf`
系 4, p.9).
If `y(a) ≅ y(b)` then `a ≅ b`. -/
theorem nonempty_iso_of_yoneda_iso {a b : C} (h : Nonempty (yoneda.obj a ≅ yoneda.obj b)) :
    Nonempty (a ≅ b) :=
  h.map Yoneda.fullyFaithful.preimageIso

/-- `ALGD-C1-YONEDA-05`, `ALGD-SUP-KANSHORT-05` (定理 5, p.5; restated as `kan_extension_short.pdf`
定理 5, p.9).
If there are bijections `Hom_C(x, a) ≅ Hom_C(x, b)` natural in `x ∈ C`, then `a ≅ b`.
Naturality in `x` is stated as `e (g ∘ h) = (e h) ∘ g` for `g : x' → x`, that is,
`e (g ≫ h) = g ≫ e h`. -/
theorem nonempty_iso_of_natural_equiv_hom_to {a b : C} (e : ∀ x : C, (x ⟶ a) ≃ (x ⟶ b))
    (he : ∀ {x x' : C} (g : x' ⟶ x) (h : x ⟶ a), e x' (g ≫ h) = g ≫ e x h) :
    Nonempty (a ≅ b) :=
  ⟨Yoneda.ext a b (fun {x} ↦ e x) (fun {x} ↦ (e x).symm) (fun _ ↦ (e _).symm_apply_apply _)
    (fun _ ↦ (e _).apply_symm_apply _) he⟩

/-- `ALGD-C1-YONEDA-06`, `ALGD-SUP-KANSHORT-06` (定理 6, p.5; restated as `kan_extension_short.pdf`
定理 6, p.9).
If there are bijections `Hom_C(a, x) ≅ Hom_C(b, x)` natural in `x ∈ C`, then `a ≅ b`.
Naturality in `x` is stated as `e (h ≫ g) = e h ≫ g` for `g : x → x'`. -/
theorem nonempty_iso_of_natural_equiv_hom_from {a b : C} (e : ∀ x : C, (a ⟶ x) ≃ (b ⟶ x))
    (he : ∀ {x x' : C} (h : a ⟶ x) (g : x ⟶ x'), e x' (h ≫ g) = e x h ≫ g) :
    Nonempty (a ≅ b) := by
  refine ⟨Coyoneda.ext a b (fun {x} ↦ e x) (fun {x} ↦ (e x).symm)
    (fun _ ↦ (e _).symm_apply_apply _) (fun _ ↦ (e _).apply_symm_apply _) ?_⟩
  intro x x' f g
  apply (e x').injective
  rw [Equiv.apply_symm_apply, he, Equiv.apply_symm_apply]

/-- `ALGD-C1-YONEDA-07` (補題 7, p.6).
Let `F : A → B`, `G : A → E`, `K : B → E`, and let `θ_a : K(F a) → G a` for each
`a ∈ A`. Write `θ̃_a : y(F a) ⇒ Hom_E(K−, G a)` for the natural transformation that
corresponds to `θ_a` under the Yoneda lemma, with `P := Hom_E(K−, G a)`. Then the
family `θ̃` is natural in `a` if and only if `θ` is natural in `a`.

In Lean, `Hom_E(K−, G a)` is `K.op ⋙ yoneda.obj (G.obj a)`, and `θ̃_a` is
`yonedaEquiv.symm (θ a)`. Naturality of `θ̃` is the commutativity of the source's
diagram (8): `y(F f)` followed by `θ̃_{a'}` equals `θ̃_a` followed by `G f ∘ −`.
`B` and `E` share the hom universe `v`, so that `Hom_E(K−, G a)` is a presheaf on
`B` with values in `Type v`. -/
theorem yonedaEquiv_symm_natural_iff_natural {A B E : Type*} [Category A] [Category.{v} B]
    [Category.{v} E] (F : A ⥤ B) (G : A ⥤ E) (K : B ⥤ E)
    (θ : ∀ a : A, K.obj (F.obj a) ⟶ G.obj a) :
    (∀ ⦃a a' : A⦄ (f : a ⟶ a'),
        yoneda.map (F.map f) ≫ (yonedaEquiv (F := K.op ⋙ yoneda.obj (G.obj a'))).symm (θ a') =
          (yonedaEquiv (F := K.op ⋙ yoneda.obj (G.obj a))).symm (θ a) ≫
            Functor.whiskerLeft K.op (yoneda.map (G.map f))) ↔
      ∀ ⦃a a' : A⦄ (f : a ⟶ a'), K.map (F.map f) ≫ θ a' = θ a ≫ G.map f := by
  have key : ∀ ⦃a a' : A⦄ (f : a ⟶ a'),
      (yoneda.map (F.map f) ≫ (yonedaEquiv (F := K.op ⋙ yoneda.obj (G.obj a'))).symm (θ a') =
          (yonedaEquiv (F := K.op ⋙ yoneda.obj (G.obj a))).symm (θ a) ≫
            Functor.whiskerLeft K.op (yoneda.map (G.map f))) ↔
        K.map (F.map f) ≫ θ a' = θ a ≫ G.map f := by
    intro a a' f
    rw [← yonedaEquiv.injective.eq_iff, ← yonedaEquiv_naturality, yonedaEquiv_comp]
    simp
  exact ⟨fun h _ _ f ↦ (key f).1 (h f), fun h _ _ f ↦ (key f).2 (h f)⟩

/-- `ALGD-C1-YONEDA-09` (命題 9, p.7).
Let `F G : C → D`. If there are bijections `Hom_D(d, F c) ≅ Hom_D(d, G c)` natural in
`c ∈ C` and `d ∈ D`, then `F ≅ G`.

A family of bijections natural in both variables is encoded as a natural isomorphism
`F ⋙ yoneda ≅ G ⋙ yoneda` of functors `C ⥤ Dᵒᵖ ⥤ Type w`, where `w` is the hom universe of
`D`: its component at `c` is a natural isomorphism in `d`, and its naturality square is
naturality in `c`. The hom universes of `C` and `D` are independent. The same statement with
the bijections and the two naturality equations written out is
`nonempty_iso_of_natural_equiv_hom_to_obj`. -/
theorem nonempty_iso_of_yoneda_comp_iso {D : Type*} [Category.{w} D] {F G : C ⥤ D}
    (h : Nonempty (F ⋙ yoneda ≅ G ⋙ yoneda)) : Nonempty (F ≅ G) :=
  h.map (Functor.FullyFaithful.whiskeringRight Yoneda.fullyFaithful C).preimageIso

/-- The natural isomorphism `F ⋙ yoneda ≅ G ⋙ yoneda` that packages a family of bijections
`e c d : Hom_D(d, F c) ≅ Hom_D(d, G c)` natural in `d ∈ D` (`hd`) and in `c ∈ C` (`hc`). This
is the hypothesis of `nonempty_iso_of_yoneda_comp_iso`. Its component at `c` and `d` is
`e c d`; see `yonedaCompIsoOfNaturalEquiv_hom_app_app`. -/
def yonedaCompIsoOfNaturalEquiv {D : Type*} [Category.{w} D] {F G : C ⥤ D}
    (e : ∀ (c : C) (d : D), (d ⟶ F.obj c) ≃ (d ⟶ G.obj c))
    (hd : ∀ (c : C) {d d' : D} (g : d' ⟶ d) (h : d ⟶ F.obj c), e c d' (g ≫ h) = g ≫ e c d h)
    (hc : ∀ {c c' : C} (f : c ⟶ c') (d : D) (h : d ⟶ F.obj c),
      e c' d (h ≫ F.map f) = e c d h ≫ G.map f) :
    F ⋙ yoneda ≅ G ⋙ yoneda :=
  NatIso.ofComponents
    (fun c ↦ NatIso.ofComponents (fun d ↦ Equiv.toIso (e c d.unop))
      (fun g ↦ by
        ext h
        exact hd c g.unop h))
    (fun f ↦ by
      ext d h
      exact hc f d.unop h)

/-- The component of `yonedaCompIsoOfNaturalEquiv e hd hc` at `c` and `d` is the given
bijection `e c d`. -/
theorem yonedaCompIsoOfNaturalEquiv_hom_app_app {D : Type*} [Category.{w} D] {F G : C ⥤ D}
    (e : ∀ (c : C) (d : D), (d ⟶ F.obj c) ≃ (d ⟶ G.obj c))
    (hd : ∀ (c : C) {d d' : D} (g : d' ⟶ d) (h : d ⟶ F.obj c), e c d' (g ≫ h) = g ≫ e c d h)
    (hc : ∀ {c c' : C} (f : c ⟶ c') (d : D) (h : d ⟶ F.obj c),
      e c' d (h ≫ F.map f) = e c d h ≫ G.map f)
    (c : C) (d : D) (h : d ⟶ F.obj c) :
    ((yonedaCompIsoOfNaturalEquiv e hd hc).hom.app c).app (op d) h = e c d h :=
  rfl

/-- The unbundled form of 命題 9 (`ALGD-C1-YONEDA-09`, p.7), with the hypothesis as the source
states it. Let `F G : C → D`. If there are bijections `e c d : Hom_D(d, F c) ≅ Hom_D(d, G c)`
natural in `c ∈ C` and `d ∈ D`, then `F ≅ G`.

Naturality in `d` is `e (h ∘ g) = (e h) ∘ g` for `g : d' → d`, that is
`e c d' (g ≫ h) = g ≫ e c d h`. Naturality in `c` is `e (F f ∘ h) = G f ∘ (e h)` for
`f : c → c'`, that is `e c' d (h ≫ F.map f) = e c d h ≫ G.map f`. The proof packages `e` into
the isomorphism `F ⋙ yoneda ≅ G ⋙ yoneda` and applies `nonempty_iso_of_yoneda_comp_iso`. -/
theorem nonempty_iso_of_natural_equiv_hom_to_obj {D : Type*} [Category.{w} D] {F G : C ⥤ D}
    (e : ∀ (c : C) (d : D), (d ⟶ F.obj c) ≃ (d ⟶ G.obj c))
    (hd : ∀ (c : C) {d d' : D} (g : d' ⟶ d) (h : d ⟶ F.obj c), e c d' (g ≫ h) = g ≫ e c d h)
    (hc : ∀ {c c' : C} (f : c ⟶ c') (d : D) (h : d ⟶ F.obj c),
      e c' d (h ≫ F.map f) = e c d h ≫ G.map f) :
    Nonempty (F ≅ G) :=
  nonempty_iso_of_yoneda_comp_iso ⟨yonedaCompIsoOfNaturalEquiv e hd hc⟩

/-- `ALGD-C1-YONEDA-10` (定理 10, p.7).
The bijection `φ_{a,P}` of 定理 1 is natural in `a`: for `f : a → b` and
`θ : y(b) ⇒ P`, `P f (φ_{b,P} θ) = φ_{a,P} (θ ∘ y(f))`.

This is the naturality square that the source proves. Its closing restatement, a natural
isomorphism `Hom_Ĉ(y(−), P) ⇒ P`, is `yonedaEquiv_natIso_in_object`. -/
theorem yonedaEquiv_natural_in_object {a b : C} (P : Cᵒᵖ ⥤ Type v) (f : a ⟶ b)
    (θ : yoneda.obj b ⟶ P) :
    P.map f.op (yonedaEquiv θ) = yonedaEquiv (yoneda.map f ≫ θ) :=
  yonedaEquiv_naturality θ f

/-- The bundled form of 定理 10 (`ALGD-C1-YONEDA-10`, p.7): for `P : C^op → Set`, the
bijections `φ_{a,P}` form a natural isomorphism `Hom_Ĉ(y(−), P) ⇒ P`.

`Hom_Ĉ(y(−), P)` is `yoneda.op ⋙ yoneda.obj P : Cᵒᵖ ⥤ Type (max u v)`, where the second
`yoneda` is the Yoneda embedding of `Ĉ`. It sends `f : a → b` to `θ ↦ θ ∘ y(f)`, the first
part of the statement. Its values are in `Type (max u v)`, so `P` is followed by
`uliftFunctor.{u}`. The component of the isomorphism at `a` sends `θ` to `θ_a(id_a)`, lifted.
The isomorphism is mathlib's `yonedaOpCompYonedaObj P`, the two-variable
`largeCurriedYonedaLemma` evaluated at `P`. -/
theorem yonedaEquiv_natIso_in_object (P : Cᵒᵖ ⥤ Type v) :
    (∀ {a b : C} (f : a ⟶ b) (θ : yoneda.obj b ⟶ P),
        (yoneda.op ⋙ yoneda.obj P).map f.op θ = yoneda.map f ≫ θ) ∧
      ∃ φ : yoneda.op ⋙ yoneda.obj P ≅ P ⋙ uliftFunctor.{u},
        ∀ (a : C) (θ : yoneda.obj a ⟶ P), (φ.hom.app (op a) θ).down = θ.app (op a) (𝟙 a) :=
  ⟨fun _ _ ↦ rfl, yonedaOpCompYonedaObj P, fun _ _ ↦ rfl⟩

/-- `ALGD-C1-YONEDA-11` (定理 11, p.8).
The bijection `φ_{a,P}` of 定理 1 is natural in `P`: for `σ : P ⇒ Q` and
`θ : y(a) ⇒ P`, `σ_a (φ_{a,P} θ) = φ_{a,Q} (σ ∘ θ)`.

This is the naturality square that the source proves. Its closing restatement, a natural
isomorphism `Hom_Ĉ(y(a), −) ⇒ ev_a`, is `yonedaEquiv_natIso_in_presheaf`. -/
theorem yonedaEquiv_natural_in_presheaf (a : C) {P Q : Cᵒᵖ ⥤ Type v} (σ : P ⟶ Q)
    (θ : yoneda.obj a ⟶ P) :
    σ.app (op a) (yonedaEquiv θ) = yonedaEquiv (θ ≫ σ) :=
  (yonedaEquiv_comp θ σ).symm

/-- The bundled form of 定理 11 (`ALGD-C1-YONEDA-11`, p.8): for an object `a`, the bijections
`φ_{a,P}` form a natural isomorphism `Hom_Ĉ(y(a), −) ⇒ ev_a`.

`Hom_Ĉ(y(a), −)` is `coyoneda.obj (op (yoneda.obj a)) : (Cᵒᵖ ⥤ Type v) ⥤ Type (max u v)`. It
sends `σ : P ⇒ Q` to `θ ↦ σ ∘ θ`, the first part of the statement. `ev_a` is
`(evaluation Cᵒᵖ (Type v)).obj (op a)`, followed by `uliftFunctor.{u}` because the hom-sets of
`Ĉ` are in `Type (max u v)`. The component of the isomorphism at `P` sends `θ` to `θ_a(id_a)`,
lifted. The isomorphism is the component at `a` of mathlib's two-variable
`largeCurriedYonedaLemma`. -/
theorem yonedaEquiv_natIso_in_presheaf (a : C) :
    (∀ {P Q : Cᵒᵖ ⥤ Type v} (σ : P ⟶ Q) (θ : yoneda.obj a ⟶ P),
        (coyoneda.obj (op (yoneda.obj a))).map σ θ = θ ≫ σ) ∧
      ∃ φ : coyoneda.obj (op (yoneda.obj a)) ≅
          (evaluation Cᵒᵖ (Type v)).obj (op a) ⋙ uliftFunctor.{u},
        ∀ (P : Cᵒᵖ ⥤ Type v) (θ : yoneda.obj a ⟶ P),
          (φ.hom.app P θ).down = θ.app (op a) (𝟙 a) :=
  ⟨fun _ _ ↦ rfl, largeCurriedYonedaLemma.app (op a), fun _ _ ↦ rfl⟩

/-- mathlib's uncurried two-variable Yoneda lemma `yonedaLemma C`, an isomorphism of functors
`Cᵒᵖ × (Cᵒᵖ ⥤ Type v) ⥤ Type (max u v)`, has the same components as the one-variable forms of
定理 10 and 定理 11: at `(a, P)` it sends `θ` to `θ_a(id_a)`, lifted. -/
theorem yonedaLemma_hom_app_down (a : C) (P : Cᵒᵖ ⥤ Type v) (θ : yoneda.obj a ⟶ P) :
    ((yonedaLemma C).hom.app (op a, P) θ).down = θ.app (op a) (𝟙 a) :=
  rfl

/-! ## Axiom audit

Each verified declaration must depend only on Lean's standard axioms. The expected
output is pinned with `#guard_msgs`, so `lake build` fails if it changes. The declarations
that a ledger row names after its leading declaration are pinned as well. -/

/-- info: 'ProjectEpisteme.AlgD.Yoneda.homFunctor_obj_map' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms homFunctor_obj_map

/-- info: 'ProjectEpisteme.AlgD.Yoneda.homFunctor_map_id_comp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms homFunctor_map_id_comp

/-- info: 'ProjectEpisteme.AlgD.Yoneda.homBifunctor_obj_map' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms homBifunctor_obj_map

/-- info: 'ProjectEpisteme.AlgD.Yoneda.homBifunctor_map_id_comp' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms homBifunctor_map_id_comp

/-- info: 'ProjectEpisteme.AlgD.Yoneda.yoneda_bijective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms yoneda_bijective

/-- info: 'ProjectEpisteme.AlgD.Yoneda.coyoneda_bijective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms coyoneda_bijective

/-- info: 'ProjectEpisteme.AlgD.Yoneda.yoneda_map_bijective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms yoneda_map_bijective

/-- info: 'ProjectEpisteme.AlgD.Yoneda.isIso_iff_isIso_yonedaEquiv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms isIso_iff_isIso_yonedaEquiv

/-- info: 'ProjectEpisteme.AlgD.Yoneda.nonempty_iso_of_yoneda_iso' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms nonempty_iso_of_yoneda_iso

/-- info: 'ProjectEpisteme.AlgD.Yoneda.nonempty_iso_of_natural_equiv_hom_to' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms nonempty_iso_of_natural_equiv_hom_to

/-- info: 'ProjectEpisteme.AlgD.Yoneda.nonempty_iso_of_natural_equiv_hom_from' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms nonempty_iso_of_natural_equiv_hom_from

/-- info: 'ProjectEpisteme.AlgD.Yoneda.yonedaEquiv_symm_natural_iff_natural' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms yonedaEquiv_symm_natural_iff_natural

/-- info: 'ProjectEpisteme.AlgD.Yoneda.nonempty_iso_of_yoneda_comp_iso' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms nonempty_iso_of_yoneda_comp_iso

/-- info: 'ProjectEpisteme.AlgD.Yoneda.yonedaCompIsoOfNaturalEquiv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms yonedaCompIsoOfNaturalEquiv

/-- info: 'ProjectEpisteme.AlgD.Yoneda.yonedaCompIsoOfNaturalEquiv_hom_app_app' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms yonedaCompIsoOfNaturalEquiv_hom_app_app

/-- info: 'ProjectEpisteme.AlgD.Yoneda.nonempty_iso_of_natural_equiv_hom_to_obj' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms nonempty_iso_of_natural_equiv_hom_to_obj

/-- info: 'ProjectEpisteme.AlgD.Yoneda.yonedaEquiv_natural_in_object' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms yonedaEquiv_natural_in_object

/-- info: 'ProjectEpisteme.AlgD.Yoneda.yonedaEquiv_natIso_in_object' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms yonedaEquiv_natIso_in_object

/-- info: 'ProjectEpisteme.AlgD.Yoneda.yonedaEquiv_natural_in_presheaf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms yonedaEquiv_natural_in_presheaf

/-- info: 'ProjectEpisteme.AlgD.Yoneda.yonedaEquiv_natIso_in_presheaf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms yonedaEquiv_natIso_in_presheaf

/-- info: 'ProjectEpisteme.AlgD.Yoneda.yonedaLemma_hom_app_down' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms yonedaLemma_hom_app_down

end ProjectEpisteme.AlgD.Yoneda
