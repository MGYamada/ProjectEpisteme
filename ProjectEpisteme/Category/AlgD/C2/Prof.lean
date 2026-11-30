/-
Copyright (c) 2026 Masahiko G. Yamada. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.CategoryTheory.Category.Cat
public import Mathlib.CategoryTheory.Comma.Basic
public import Mathlib.CategoryTheory.Functor.Currying
public import Mathlib.CategoryTheory.Functor.KanExtension.Dense
public import Mathlib.CategoryTheory.GuitartExact.KanExtension
public import Mathlib.CategoryTheory.Limits.Shapes.BinaryProducts.BinaryProducts
public import Mathlib.CategoryTheory.Limits.Types.Colimits
public import Mathlib.CategoryTheory.Profunctor.Comp
public import ProjectEpisteme.Category.Basic.Comma

/-!
# alg-d, Chapter 2: ココンマ圏とprofunctor (Cocomma categories and profunctors)

Source: alg-d, 「全ての概念はKan拡張である」, Chapter 2, `profunctor.pdf`
(<https://alg-d.com/math/kan_extension/profunctor.pdf>), printed date 2026-08-13,
SHA-256 `aa3a5613d08d63180c9baef015cad182d98400ff99a92306da084cd4e534fb48`,
retrieved 2026-11-30. Ledger: `docs/ledger/algd/C2-PROF.md`.

This module verifies every row of the ledger: §1 (命題 1 and 定理 2), §2 with the coend formula
(命題 3), and §3–§4 up to Comma(A, B) ≃ Prof(A, B) ≃ Cocomma(A, B).

## Conventions

* In a category `C`, a span `a ← c → b` is a `BinaryFan a b` and a cospan `a → c ← b` is a
  `BinaryCofan a b`. `Span(a, b)` and `Cospan(a, b)` are the categories of binary fans and cofans,
  whose morphisms are the source's commuting triangles.
* `Cat` is mathlib's `Cat.{u, u}` of small categories. Its morphisms are functors, and the
  triangles in `Span(A, B)` and `Cospan(A, B)` commute strictly, as in the source.
* For a cospan `A →F C ←G B`, `G ↓ F` is mathlib's `Comma G F`: objects `⟨b, a, f : Gb → Fa⟩`.
* A profunctor `P : C ⇸ D` is mathlib's `Profunctor.{u} C D = C ⥤ Dᵒᵖ ⥤ Type u`, so
  `P(d, c) = (P.obj c).obj (op d)`. The Yoneda embedding `y` is `yoneda`, which is mathlib's
  identity profunctor `Profunctor.id`.
* `Φ⟨F, G⟩` is formalized as `Hom_C(G−, F□) = G^* ∘ F` (`phiHom`), which is isomorphic to the
  source's `(G†y) ∘ F` (`phiObj_iso`), so that `Φ(H)` acts by `f ↦ Hf`. The source's `τ^H` and
  `Φ(H) := τ^H F` are `tau` and `phiObjMap`, and `phiObjFunctorIso` compares the source's functor
  with this one.
* `Ψ` and `Λ` are related by an explicit natural bijection (`psiHomEquiv`), and `Ψ(H)` is the map it
  induces.
-/

@[expose] public section

noncomputable section

namespace ProjectEpisteme.AlgD.Prof

open CategoryTheory Limits Functor Opposite

universe w v u u₁ u₂ u₃ u₄ v₁ v₂ v₃ v₄

/-! ## §1 Spans, cospans and the comma functor -/

section Spans

variable {C : Type u} [Category.{v} C]

/-- `ALGD-C2-PROF-D01` (定義, p.1).
A span `a ← c → b` is a pair of morphisms with a common domain, and a cospan `a → c ← b` a pair
with a common codomain: mathlib's `BinaryFan a b` and `BinaryCofan a b`. -/
theorem span_cospan (a b : C) :
    (∀ {c : C} (f : c ⟶ a) (g : c ⟶ b),
      (BinaryFan.mk f g).pt = c ∧ (BinaryFan.mk f g).fst = f ∧ (BinaryFan.mk f g).snd = g) ∧
    (∀ {c : C} (f : a ⟶ c) (g : b ⟶ c),
      (BinaryCofan.mk f g).pt = c ∧ (BinaryCofan.mk f g).inl = f ∧ (BinaryCofan.mk f g).inr = g) :=
  ⟨fun _ _ ↦ ⟨rfl, rfl, rfl⟩, fun _ _ ↦ ⟨rfl, rfl, rfl⟩⟩

/-- `ALGD-C2-PROF-D02` (定義, p.1–2).
`Span(a, b)`, the category of spans from `a` to `b`: a morphism `⟨f, g⟩ → ⟨f', g'⟩` is
`h : c → c'` with `f' ∘ h = f` and `g' ∘ h = g` (`spanHomEquiv`). -/
abbrev Span (a b : C) : Type _ := BinaryFan a b

/-- `ALGD-C2-PROF-D03` (prose, p.2).
`Cospan(a, b)`, the category of cospans from `a` to `b`: a morphism `⟨f, g⟩ → ⟨f', g'⟩` is
`h : c → c'` with `h ∘ f = f'` and `h ∘ g = g'` (`cospanHomEquiv`). -/
abbrev Cospan (a b : C) : Type _ := BinaryCofan a b

/-- Morphisms of `Span(a, b)` are the morphisms `h` making both triangles commute. -/
def spanHomEquiv {a b : C} (s t : Span a b) :
    (s ⟶ t) ≃ {h : s.pt ⟶ t.pt // h ≫ t.fst = s.fst ∧ h ≫ t.snd = s.snd} where
  toFun m := ⟨m.hom, m.w ⟨.left⟩, m.w ⟨.right⟩⟩
  invFun h := { hom := h.1, w := by rintro ⟨⟨⟩⟩; exacts [h.2.1, h.2.2] }
  left_inv _ := rfl
  right_inv _ := rfl

/-- Morphisms of `Cospan(a, b)` are the morphisms `h` making both triangles commute. -/
def cospanHomEquiv {a b : C} (s t : Cospan a b) :
    (s ⟶ t) ≃ {h : s.pt ⟶ t.pt // s.inl ≫ h = t.inl ∧ s.inr ≫ h = t.inr} where
  toFun m := ⟨m.hom, m.w ⟨.left⟩, m.w ⟨.right⟩⟩
  invFun h := { hom := h.1, w := by rintro ⟨⟨⟩⟩; exacts [h.2.1, h.2.2] }
  left_inv _ := rfl
  right_inv _ := rfl

end Spans

section CommaFunctor

variable {A B : Cat.{u, u}}

/-- `ALGD-C2-PROF-R01` (prose and footnote 1, p.2).
For a cospan `A →F C ←G B` of small categories, the comma category `G ↓ F` with its projections
is a span `A ← G ↓ F → B`. -/
def commaSpan (s : Cospan A B) : Span A B :=
  BinaryFan.mk (P := Cat.of (Comma s.inr.toFunctor s.inl.toFunctor))
    (Comma.snd s.inr.toFunctor s.inl.toFunctor).toCatHom
    (Comma.fst s.inr.toFunctor s.inl.toFunctor).toCatHom

variable {s t : Cospan A B} (H : s ⟶ t)

lemma inl_comp_hom : s.inl.toFunctor ⋙ H.hom.toFunctor = t.inl.toFunctor :=
  congrArg Cat.Hom.toFunctor (H.w ⟨.left⟩)

lemma inr_comp_hom : s.inr.toFunctor ⋙ H.hom.toFunctor = t.inr.toFunctor :=
  congrArg Cat.Hom.toFunctor (H.w ⟨.right⟩)

/-- The functor `↓H : G ↓ F → L ↓ K` induced by a morphism `H` of cospans,
`⟨b, a, f⟩ ↦ ⟨b, a, H f⟩`. -/
@[simps]
def commaMap :
    Comma s.inr.toFunctor s.inl.toFunctor ⥤ Comma t.inr.toFunctor t.inl.toFunctor where
  obj X := ⟨X.left, X.right,
    eqToHom (Functor.congr_obj (inr_comp_hom H) X.left).symm ≫ H.hom.toFunctor.map X.hom ≫
      eqToHom (Functor.congr_obj (inl_comp_hom H) X.right)⟩
  map {X Y} f := ⟨f.left, f.right, by
    rw [Functor.congr_hom (inr_comp_hom H).symm f.left,
      Functor.congr_hom (inl_comp_hom H).symm f.right]
    simp only [Functor.comp_map, Category.assoc, eqToHom_trans_assoc, eqToHom_refl,
      Category.id_comp]
    rw [← H.hom.toFunctor.map_comp_assoc, ← H.hom.toFunctor.map_comp_assoc, f.w]⟩

lemma commaMap_id : commaMap (𝟙 s) = 𝟭 _ := by
  fapply CategoryTheory.Functor.ext
  · intro X
    cases X
    dsimp [commaMap]
    simp
  · intro X Y f
    ext
    · rw [Comma.comp_left, Comma.comp_left, Comma.eqToHom_left, Comma.eqToHom_left]
      dsimp [commaMap]
      erw [eqToHom_refl, Category.id_comp, eqToHom_refl, Category.comp_id]
    · rw [Comma.comp_right, Comma.comp_right, Comma.eqToHom_right, Comma.eqToHom_right]
      dsimp [commaMap]
      erw [eqToHom_refl, Category.id_comp, eqToHom_refl, Category.comp_id]

lemma commaMap_comp {r : Cospan A B} (H' : t ⟶ r) :
    commaMap (H ≫ H') = commaMap H ⋙ commaMap H' := by
  fapply CategoryTheory.Functor.ext
  · intro X
    refine congrArg (Comma.mk X.left X.right) ?_
    show _ = eqToHom _ ≫ H'.hom.toFunctor.map
      (eqToHom _ ≫ H.hom.toFunctor.map X.hom ≫ eqToHom _) ≫ eqToHom _
    rw [H'.hom.toFunctor.map_comp, H'.hom.toFunctor.map_comp]
    erw [eqToHom_map, eqToHom_map]
    simp only [Category.assoc]
    erw [eqToHom_trans_assoc, eqToHom_trans]
    rfl
  · intro X Y f
    ext
    · rw [Comma.comp_left, Comma.comp_left]
      erw [Comma.eqToHom_left, Comma.eqToHom_left]
      dsimp [commaMap]
      erw [eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id]
    · rw [Comma.comp_right, Comma.comp_right]
      erw [Comma.eqToHom_right, Comma.eqToHom_right]
      dsimp [commaMap]
      erw [eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id]

variable (A B) in
/-- `ALGD-C2-PROF-01` (命題 1, p.2–3).
Taking comma categories is a functor `↓ : Cospan(A, B) → Span(A, B)`,
`(A →F C ←G B) ↦ (A ← G ↓ F → B)`, with `↓H` given by the universal property of the comma
category. -/
def commaFunctor : Cospan A B ⥤ Span A B where
  obj := commaSpan
  map H := (spanHomEquiv _ _).symm ⟨(commaMap H).toCatHom, rfl, rfl⟩
  map_id s := by
    apply (spanHomEquiv _ _).injective
    ext1
    exact Cat.Hom.ext (commaMap_id (s := s))
  map_comp H H' := by
    apply (spanHomEquiv _ _).injective
    ext1
    exact Cat.Hom.ext (commaMap_comp H H')

end CommaFunctor

section Cocomma

variable {A B : Cat.{u, u}}

/-- `Hom_{Span}(⟨F, G⟩, ↓⟨R₀, R₁⟩) ≅ Hom(R₁G, R₀F)`, by the strict universal property of the comma
category `R₁ ↓ R₀`. -/
def spanCommaHomEquiv (x : Span A B) (z : Cospan A B) :
    (x ⟶ (commaFunctor A B).obj z) ≃
      (x.snd.toFunctor ⋙ z.inr.toFunctor ⟶ x.fst.toFunctor ⋙ z.inl.toFunctor) :=
  (spanHomEquiv x _).trans <|
    (Equiv.subtypeEquiv (Cat.Hom.equivFunctor _ _) (fun h ↦ by
      constructor
      · rintro ⟨h₁, h₂⟩
        exact ⟨congrArg Cat.Hom.toFunctor h₂, congrArg Cat.Hom.toFunctor h₁⟩
      · rintro ⟨h₁, h₂⟩
        exact ⟨Cat.Hom.ext h₂, Cat.Hom.ext h₁⟩)).trans
      (Comma.liftEquiv _ _ _ _)

lemma spanCommaHomEquiv_app (x : Span A B) (z : Cospan A B) (m : x ⟶ (commaFunctor A B).obj z)
    (c : x.pt) :
    (spanCommaHomEquiv x z m).app c =
      eqToHom (congrArg z.inr.toFunctor.obj
          (Functor.congr_obj (congrArg Cat.Hom.toFunctor (m.w ⟨.right⟩)) c).symm) ≫
        (m.hom.toFunctor.obj c).hom ≫
          eqToHom (congrArg z.inl.toFunctor.obj
            (Functor.congr_obj (congrArg Cat.Hom.toFunctor (m.w ⟨.left⟩)) c)) :=
  Comma.liftEquiv_apply_app _ _ _ _ _ c

lemma eqToHom_conj_conj_heq {D : Type*} [Category D] {U V W X Y Z : D} (a : U = V) (b : V = W)
    (f : W ⟶ X) (c : X = Y) (d : Y = Z) :
    eqToHom a ≫ (eqToHom b ≫ f ≫ eqToHom c) ≫ eqToHom d ≍ f := by
  subst a b c d
  simp

variable {L : Span A B ⥤ Cospan A B} (adj : L ⊣ commaFunctor A B)

/-- `ALGD-C2-PROF-D04` (prose, p.3).
For a left adjoint `↑` of `↓` with unit `η` and a span `A ←F C →G B` with
`↑⟨F, G⟩ = (A →Q₀ F↑G ←Q₁ B)`, `κ̄ : Q₁G ⇒ Q₀F` is the transformation of the comma category
`Q₁ ↓ Q₀` composed with `η⟨F,G⟩ : C → Q₁ ↓ Q₀`. -/
def kappaBar (x : Span A B) :
    x.snd.toFunctor ⋙ (L.obj x).inr.toFunctor ⟶ x.fst.toFunctor ⋙ (L.obj x).inl.toFunctor :=
  spanCommaHomEquiv x (L.obj x) (adj.unit.app x)

/-- `H ↦ Hκ̄`, for a morphism `H : ↑⟨F, G⟩ → ⟨R₀, R₁⟩` of cospans. -/
def cocommaMap (x : Span A B) (z : Cospan A B) (H : L.obj x ⟶ z) :
    x.snd.toFunctor ⋙ z.inr.toFunctor ⟶ x.fst.toFunctor ⋙ z.inl.toFunctor :=
  eqToHom (congrArg (x.snd.toFunctor ⋙ ·) (inr_comp_hom H).symm) ≫
    Functor.whiskerRight (kappaBar adj x) H.hom.toFunctor ≫
      eqToHom (congrArg (x.fst.toFunctor ⋙ ·) (inl_comp_hom H))

lemma cocommaMap_eq (x : Span A B) (z : Cospan A B) (H : L.obj x ⟶ z) :
    cocommaMap adj x z H = spanCommaHomEquiv x z (adj.homEquiv x z H) := by
  rw [Adjunction.homEquiv_unit]
  ext c
  simp only [cocommaMap, kappaBar, NatTrans.comp_app, eqToHom_app, Functor.whiskerRight_app]
  rw [spanCommaHomEquiv_app, spanCommaHomEquiv_app, Functor.map_comp]
  erw [Functor.map_comp, eqToHom_map, eqToHom_map, commaMap_obj_hom]
  exact eq_of_heq ((eqToHom_conj_conj_heq _ _ _ _ _).trans (eqToHom_conj_conj_heq _ _ _ _ _).symm)

/-- `ALGD-C2-PROF-02` (定理 2, p.3–6).
If `↓` has a left adjoint `↑`, then `⟨F↑G, Q₀, Q₁, κ̄⟩` is a cocomma category: for a category `X`,
`R₀ : A → X`, `R₁ : B → X` and `β : R₁G ⇒ R₀F` there is a unique `H : F↑G → X` with `HQ₀ = R₀`,
`HQ₁ = R₁` (a morphism of cospans `↑⟨F, G⟩ → ⟨R₀, R₁⟩`) and `Hκ̄ = β`. -/
theorem cocomma_universal (x : Span A B) (z : Cospan A B)
    (β : x.snd.toFunctor ⋙ z.inr.toFunctor ⟶ x.fst.toFunctor ⋙ z.inl.toFunctor) :
    ∃! H : L.obj x ⟶ z, cocommaMap adj x z H = β := by
  have : cocommaMap adj x z = (adj.homEquiv x z).trans (spanCommaHomEquiv x z) :=
    funext (cocommaMap_eq adj x z)
  rw [this]
  exact Equiv.bijective _ |>.existsUnique β

end Cocomma

/-! ## §2 Profunctors -/

section Profunctors

variable (C D : Type u) [SmallCategory C] [SmallCategory D]

/-- `ALGD-C2-PROF-D05` (定義, p.7, footnote 2).
For small categories `C` and `D`, a profunctor `P : C ⇸ D` is a functor `C → D̂`: mathlib's
`Profunctor.{u} C D`. -/
theorem profunctor_def : Profunctor.{u} C D = (C ⥤ Dᵒᵖ ⥤ Type u) :=
  rfl

/-- `Prof(C, D) := Set^{D^op × C}`. -/
abbrev ProfSet : Type _ := Dᵒᵖ × C ⥤ Type u

/-- `ALGD-C2-PROF-D06` (prose, p.7).
By `Hom_Cat(A × B, C) ≅ Hom_Cat(A, C^B)`, a profunctor `P : C → D̂` is identified with a functor
`D^op × C → Set`, and the category of profunctors from `C` to `D` is `Prof(C, D) := Set^{D^op × C}`:
the bijection on functors (`Functor.curryingFlipEquiv`) underlies an equivalence of categories. -/
def profEquiv : Profunctor.{u} C D ≃ ProfSet C D :=
  Functor.curryingFlipEquiv

/-- The equivalence of categories `Profunctor C D ≌ Prof(C, D)` behind `profEquiv`. -/
def profCatEquiv : Profunctor.{u} C D ≌ ProfSet C D :=
  flipping.trans currying

variable {A B C : Type u} [SmallCategory A] [SmallCategory B] [SmallCategory C]

/-- `ALGD-C2-PROF-D07` (定義, p.7).
The composite of `P : A ⇸ B` and `Q : B ⇸ C` is `Q ◇ P := (y†Q) ∘ P : A → Ĉ`. -/
def profComp (P : Profunctor.{u} A B) (Q : Profunctor.{u} B C) : Profunctor.{u} A C :=
  P ⋙ yoneda.leftKanExtension Q

variable (C) in
/-- `ALGD-C2-PROF-D08` (prose, p.7).
The identity profunctor `id_C : C ⇸ C` is the Yoneda embedding `y : C → Ĉ`: mathlib's
`Profunctor.id`. -/
theorem profunctor_id_def : (Profunctor.id : Profunctor.{u} C C) = yoneda :=
  rfl

instance (P : Profunctor.{u} A B) : IsIso (yoneda.leftKanExtensionUnit P) :=
  (yoneda.isPointwiseLeftKanExtensionOfIsLeftKanExtension _
    (yoneda.leftKanExtensionUnit P)).isIso_hom

/-- `ALGD-C2-PROF-R02` (prose, p.7).
For `P : C ⇸ D`, `P ◇ id_C ≅ P` and `id_D ◇ P ≅ P`, by the Yoneda embedding and the left Kan
extension: `(y†P) ∘ y ≅ P` since `y` is fully faithful, and `y†y ≅ id` since `y` is dense. -/
theorem profComp_id (P : Profunctor.{u} A B) :
    Nonempty (profComp Profunctor.id P ≅ P) ∧ Nonempty (profComp P Profunctor.id ≅ P) :=
  ⟨⟨(asIso (yoneda.leftKanExtensionUnit P)).symm⟩,
    ⟨isoWhiskerLeft P (IsDense.leftKanExtensionIso yoneda) ≪≫ Functor.rightUnitor P⟩⟩

end Profunctors

/-! ### The coend formula (命題 3)

mathlib's `Profunctor.comp` is the coend composition `(X ◇ Q)(d) = ∫^c X(c, d) × Q(−, c)`. For
`F : C → D` and `E : C ⇸ B`, `F^* ◇ E = ∫^c Hom(Fc, −) × E(c)` is a pointwise left Kan extension of
`E` along `F` (`coendIsPointwise`). With `F = y` and `Hom(y(b), X) ≅ X(b)` this is 命題 3. -/

section CoendFormula

variable {C : Type u} [SmallCategory C] {D : Type u₁} [Category.{u} D]
  {B : Type u₂} [Category.{v₂} B] (F : C ⥤ D) (E : C ⥤ Bᵒᵖ ⥤ Type u)

/-- `d ↦ ∫^c Hom_D(Fc, d) × E(c)`, mathlib's coend composition `F^* ◇ E`. -/
abbrev coendKan : D ⥤ Bᵒᵖ ⥤ Type u := Profunctor.comp F.toProfunctorRev E

variable {F E} in
/-- The class of `⟨c, x, e⟩` in `∫^c Hom_D(Fc, d) × E(c)(b)`. -/
def coendMk {d : D} {b : Bᵒᵖ} (c : C) (x : F.obj c ⟶ d) (e : (E.obj c).obj b) :
    ((coendKan F E).obj d).obj b :=
  Types.coend.ι (F.toProfunctorRev.compDiagram E d b.unop) c (x, e)

lemma coendMk_surjective {d : D} {b : Bᵒᵖ} (z : ((coendKan F E).obj d).obj b) :
    ∃ (c : C) (x : F.obj c ⟶ d) (e : (E.obj c).obj b), coendMk c x e = z := by
  obtain ⟨⟨c, x, e⟩, rfl⟩ := Quot.exists_rep z
  exact ⟨c, x, e, rfl⟩

lemma coendKan_obj_map_coendMk (d : D) {b b' : Bᵒᵖ} (g : b ⟶ b') (c : C) (x : F.obj c ⟶ d)
    (e : (E.obj c).obj b) :
    ((coendKan F E).obj d).map g (coendMk c x e) = coendMk c x ((E.obj c).map g e) := by
  change coendMk c (x ≫ 𝟙 d) _ = _
  rw [Category.comp_id]
  rfl

lemma coendKan_map_app_coendMk {d d' : D} (φ : d ⟶ d') (b : Bᵒᵖ) (c : C) (x : F.obj c ⟶ d)
    (e : (E.obj c).obj b) :
    ((coendKan F E).map φ).app b (coendMk c x e) = coendMk c (x ≫ φ) e := by
  change coendMk c (x ≫ φ) ((E.obj c).map (𝟙 b) e) = _
  rw [(E.obj c).map_id]
  rfl

lemma coendMk_eq {c c' : C} (f : c ⟶ c') {d : D} {b : Bᵒᵖ} (x : F.obj c' ⟶ d)
    (e : (E.obj c).obj b) :
    coendMk (F := F) (E := E) c (F.map f ≫ x) e = coendMk c' x ((E.map f).app b e) :=
  ConcreteCategory.congr_hom (Types.coend.condition.{u, u, u}
    (F := F.toProfunctorRev.compDiagram E d b.unop) f)
    ((x, e) : (F.obj c' ⟶ d) × (E.obj c).obj b)

/-- The unit `E(c) → ∫^{c'} Hom_D(Fc', Fc) × E(c')`, `e ↦ ⟨c, id_{Fc}, e⟩`. -/
def coendUnit : E ⟶ F ⋙ coendKan F E where
  app c :=
    { app b := ↾ fun e ↦ coendMk c (𝟙 (F.obj c)) e
      naturality b b' g := by
        ext e
        exact (coendKan_obj_map_coendMk F E _ g c _ e).symm }
  naturality c c' f := by
    ext b e
    change coendMk c' (𝟙 _) ((E.map f).app b e) =
      ((coendKan F E).map (F.map f)).app b (coendMk c (𝟙 _) e)
    rw [coendKan_map_app_coendMk, ← coendMk_eq, Category.id_comp, Category.comp_id]

lemma coendKan_coconeAt_ι_app_apply (d : D) (j : CostructuredArrow F d) (b : Bᵒᵖ)
    (e : (E.obj j.left).obj b) :
    (((LeftExtension.mk (coendKan F E) (coendUnit F E)).coconeAt d).ι.app j).app b e =
      coendMk j.left j.hom e := by
  change ((coendKan F E).map j.hom).app b (coendMk j.left (𝟙 _) e) = _
  rw [coendKan_map_app_coendMk, Category.id_comp]

/-- The map out of the coend induced by a cocone over `⟨c, x : Fc → d⟩ ↦ E(c)(b)`. -/
def coendDesc (d : D) (b : Bᵒᵖ)
    (s : Cocone ((CostructuredArrow.proj F d ⋙ E) ⋙ (evaluation Bᵒᵖ (Type u)).obj b)) :
    ((coendKan F E).obj d).obj b ⟶ s.pt :=
  chosenCoend.desc (fun c ↦ ↾ fun (p : (F.obj c ⟶ d) × (E.obj c).obj b) ↦
      s.ι.app (CostructuredArrow.mk p.1) p.2)
    (by
      intro c c' f
      ext ⟨x, e⟩
      exact (ConcreteCategory.congr_hom
        (s.w (CostructuredArrow.homMk f : CostructuredArrow.mk (F.map f ≫ x) ⟶
          CostructuredArrow.mk x)) e).symm)

lemma coendDesc_coendMk (d : D) (b : Bᵒᵖ)
    (s : Cocone ((CostructuredArrow.proj F d ⋙ E) ⋙ (evaluation Bᵒᵖ (Type u)).obj b))
    (c : C) (x : F.obj c ⟶ d) (e : (E.obj c).obj b) :
    coendDesc F E d b s (coendMk c x e) = s.ι.app (CostructuredArrow.mk x) e :=
  rfl

/-- `F^* ◇ E = ∫^c Hom_D(Fc, −) × E(c)`, with `coendUnit`, is a pointwise left Kan extension of
`E` along `F`: at `d` and `b`, the coend is the colimit of `⟨c, x : Fc → d⟩ ↦ E(c)(b)`, because the
coend relation `⟨c, (F f) ≫ x, e⟩ ∼ ⟨c', x, E(f)(e)⟩` is the relation of that colimit. -/
def coendIsPointwise :
    (LeftExtension.mk (coendKan F E) (coendUnit F E)).IsPointwiseLeftKanExtension := fun d ↦
  evaluationJointlyReflectsColimits _ fun b ↦
  { desc := coendDesc F E d b
    fac := fun s j ↦ by
      refine ConcreteCategory.hom_ext _ _ (fun e ↦ ?_)
      change coendDesc F E d b s ((((LeftExtension.mk (coendKan F E)
        (coendUnit F E)).coconeAt d).ι.app j).app b e) = s.ι.app j e
      rw [coendKan_coconeAt_ι_app_apply, coendDesc_coendMk]
      rfl
    uniq := fun s m hm ↦ by
      refine ConcreteCategory.hom_ext _ _ (fun z ↦ ?_)
      obtain ⟨c, x, e, rfl⟩ := coendMk_surjective F E z
      have h := ConcreteCategory.congr_hom (hm (CostructuredArrow.mk x)) e
      change m ((((LeftExtension.mk (coendKan F E) (coendUnit F E)).coconeAt d).ι.app
        (CostructuredArrow.mk x)).app b e) = s.ι.app (CostructuredArrow.mk x) e at h
      rw [coendKan_coconeAt_ι_app_apply] at h
      exact h.trans (coendDesc_coendMk F E d b s c x e).symm }

instance : (coendKan F E).IsLeftKanExtension (coendUnit F E) :=
  (coendIsPointwise F E).isLeftKanExtension

instance : F.HasLeftKanExtension E := Functor.HasLeftKanExtension.mk _ (coendUnit F E)

/-- `F†E ≅ F^* ◇ E = ∫^c Hom_D(Fc, −) × E(c)`. -/
def coendKanIso : F.leftKanExtension E ≅ coendKan F E :=
  Functor.leftKanExtensionUnique _ (F.leftKanExtensionUnit E) _ (coendUnit F E)

end CoendFormula

section CoendComp

variable {A B C : Type u} [SmallCategory A] [SmallCategory B] [SmallCategory C]

/-- `Hom_{B̂}(y(−), X) ≅ X`, naturally in `X` (Yoneda). -/
def yonedaRevIso : (yoneda : B ⥤ Bᵒᵖ ⥤ Type u).toProfunctorRev ≅ 𝟭 (Bᵒᵖ ⥤ Type u) :=
  NatIso.ofComponents
    (fun X ↦ NatIso.ofComponents (fun b ↦ Equiv.toIso yonedaEquiv) (fun {b b'} g ↦ by
      ext f
      exact (yonedaEquiv_naturality' f g).symm))
    (fun {X X'} α ↦ by
      ext b f
      rfl)

/-- Right whiskering of an isomorphism for mathlib's coend composition. -/
def compIsoWhiskerRight {P P' : Profunctor.{u} A B} (e : P ≅ P') (R : Profunctor.{u} B C) :
    Profunctor.comp P R ≅ Profunctor.comp P' R where
  hom := Profunctor.whiskerRight R e.hom
  inv := Profunctor.whiskerRight R e.inv
  hom_inv_id := by rw [← Profunctor.comp_whiskerRight, e.hom_inv_id, Profunctor.id_whiskerRight]
  inv_hom_id := by rw [← Profunctor.comp_whiskerRight, e.inv_hom_id, Profunctor.id_whiskerRight]

/-- `P ⋙ (X ◇ Q) ≅ (P ⋙ X) ◇ Q` for mathlib's coend composition; the two differ only through
`P.map (𝟙 a) = 𝟙 (P.obj a)`. -/
def compPrecompIso {A' : Type*} [Category A'] {D' : Type*} [Category D'] (P : A' ⥤ D')
    (X : Profunctor.{u} D' B) (Q : Profunctor.{u} B C) :
    P ⋙ Profunctor.comp X Q ≅ Profunctor.comp (P ⋙ X) Q :=
  NatIso.ofComponents
    (fun a ↦ NatIso.ofComponents (fun c ↦ Iso.refl _) (fun {c c'} f ↦
      (Category.comp_id _).trans <|
        (congrArg (fun t ↦ chosenCoend.map (Profunctor.compDiagramMap X Q t f.unop))
          (P.map_id a).symm).trans (Category.id_comp _).symm))
    (fun {a a'} g ↦ by
      ext c : 2
      exact (Category.comp_id _).trans (Category.id_comp _).symm)

/-- `ALGD-C2-PROF-03` (命題 3, p.7).
For `P : A ⇸ B` and `Q : B ⇸ C`, `Q ◇ P(a) ≅ ∫^{b∈B} P(b, a) × Q(−, b)`, naturally in `a`: the
right-hand side is mathlib's coend composition `P.comp Q`. As in the source,
`y†Q(X) ≅ ∫^b Hom(y(b), X) × Q(b)` (`coendKanIso`) `≅ ∫^b X(b) × Q(b)` (Yoneda). -/
def profCompIsoComp (P : Profunctor.{u} A B) (Q : Profunctor.{u} B C) :
    profComp P Q ≅ Profunctor.comp P Q :=
  isoWhiskerLeft P (coendKanIso yoneda Q) ≪≫ compPrecompIso P yoneda.toProfunctorRev Q ≪≫
    compIsoWhiskerRight (isoWhiskerLeft P yonedaRevIso ≪≫ Functor.rightUnitor P) Q

end CoendComp

/-! ## §3 Profunctors from functors, `Φ` and the collage `Σ` -/

section FunctorProfunctors

variable {C D : Type u} [SmallCategory C] [SmallCategory D]

/-- `ALGD-C2-PROF-D09` (prose, p.8).
For `F : C → D`, the profunctors `F_* : C ⇸ D` and `F^* : D ⇸ C` are
`F_*(d, c) := Hom_D(d, Fc)` and `F^*(c, d) := Hom_D(Fc, d)`: mathlib's `F.toProfunctor` and
`F.toProfunctorRev`. -/
theorem toProfunctor_obj_obj (F : C ⥤ D) (c : C) (d : D) :
    (F.toProfunctor.obj c).obj (op d) = (d ⟶ F.obj c) ∧
      (F.toProfunctorRev.obj d).obj (op c) = (F.obj c ⟶ d) :=
  ⟨rfl, rfl⟩

variable (F : C ⥤ D)

/-- The unit `y(c) → Hom_D(F−, Fc)`, `g ↦ F g`. -/
@[simps]
def restrictedUnit : yoneda ⟶ F ⋙ F.toProfunctorRev where
  app c := yonedaMap F c
  naturality c c' g := by
    ext d f
    exact F.map_comp f g

lemma yonedaEquiv_cocone_ι {X : D} (s : Cocone (CostructuredArrow.proj F X ⋙ yoneda))
    (j : CostructuredArrow F X) {d : C} (g : d ⟶ j.left) :
    yonedaEquiv (s.ι.app (CostructuredArrow.mk (F.map g ≫ j.hom))) =
      (s.ι.app j).app (op d) g := by
  rw [← s.w (CostructuredArrow.homMk g : CostructuredArrow.mk (F.map g ≫ j.hom) ⟶ j)]
  change yonedaEquiv (yoneda.map g ≫ s.ι.app j) = _
  rw [yonedaEquiv_comp, yonedaEquiv_yoneda_map]

/-- `F^*` with `restrictedUnit` is a pointwise left Kan extension of `y` along `F`. -/
def toProfunctorRevIsPointwise :
    (LeftExtension.mk F.toProfunctorRev (restrictedUnit F)).IsPointwiseLeftKanExtension :=
  fun X ↦
  { desc := fun s ↦
      { app := fun d ↦ ↾ fun g ↦ yonedaEquiv (s.ι.app (CostructuredArrow.mk g))
        naturality := fun d d' φ ↦ by
          ext g
          change yonedaEquiv (s.ι.app (CostructuredArrow.mk (F.map φ.unop ≫ g))) =
            s.pt.map φ (yonedaEquiv (s.ι.app (CostructuredArrow.mk g)))
          rw [yonedaEquiv_naturality', ← s.w (CostructuredArrow.homMk φ.unop :
            CostructuredArrow.mk (F.map φ.unop ≫ g) ⟶ CostructuredArrow.mk g)]
          rfl }
    fac := fun s j ↦ by
      ext d g
      exact yonedaEquiv_cocone_ι F s j g
    uniq := fun s m hm ↦ by
      refine NatTrans.ext (funext fun d ↦ ?_)
      ext g
      have e : yonedaEquiv (((LeftExtension.mk _ (restrictedUnit F)).coconeAt X).ι.app
          (CostructuredArrow.mk g)) = g := by
        change F.map (𝟙 d.unop) ≫ g = g
        rw [F.map_id]
        exact Category.id_comp g
      change m.app d g = yonedaEquiv (s.ι.app (CostructuredArrow.mk g))
      rw [← hm (CostructuredArrow.mk g), yonedaEquiv_comp, e]
      rfl }

instance : F.toProfunctorRev.IsLeftKanExtension (restrictedUnit F) :=
  (toProfunctorRevIsPointwise F).isLeftKanExtension

/-- The isomorphism `F^* ≅ F†y` of R03: both are left Kan extensions of `y` along `F`, and the
isomorphism commutes with their units. -/
def toProfunctorRevIso : F.toProfunctorRev ≅ F.leftKanExtension yoneda :=
  Functor.leftKanExtensionUnique _ (restrictedUnit F) _ (F.leftKanExtensionUnit yoneda)

lemma restrictedUnit_toProfunctorRevIso_hom :
    restrictedUnit F ≫ whiskerLeft F (toProfunctorRevIso F).hom =
      F.leftKanExtensionUnit yoneda := by
  simp [toProfunctorRevIso]

@[reassoc]
lemma leftKanExtensionUnit_toProfunctorRevIso_inv :
    F.leftKanExtensionUnit yoneda ≫ whiskerLeft F (toProfunctorRevIso F).inv =
      restrictedUnit F := by
  simp [toProfunctorRevIso]

/-- `ALGD-C2-PROF-R03` (prose, p.8).
`F_*(c) = y(Fc)`, so `F_* = y ∘ F`, and `F^*(d) ≅ F†y(d)`: `F^*` is the pointwise left Kan
extension of `y` along `F`. -/
theorem toProfunctor_eq_and_toProfunctorRev_iso :
    F.toProfunctor = F ⋙ yoneda ∧ Nonempty (F.toProfunctorRev ≅ F.leftKanExtension yoneda) :=
  ⟨rfl, ⟨toProfunctorRevIso F⟩⟩

end FunctorProfunctors

section Phi

variable {A B : Cat.{u, u}}

/-- `ALGD-C2-PROF-D10` (prose, p.8).
For a cospan `A →F C ←G B`, `Φ⟨F, G⟩ := (G†y) ∘ F : A ⇸ B`. -/
def phiObj (s : Cospan A B) : Profunctor.{u} A B :=
  s.inl.toFunctor ⋙ s.inr.toFunctor.leftKanExtension yoneda

/-- The isomorphism `Φ⟨F, G⟩ = (G†y) ∘ F ≅ Hom_C(G−, F□)` of R05: the isomorphism `G†y ≅ G^*`
of R03, whiskered by `F`. -/
def phiObjIso (s : Cospan A B) :
    phiObj s ≅ s.inl.toFunctor ⋙ s.inr.toFunctor.toProfunctorRev :=
  isoWhiskerLeft s.inl.toFunctor (toProfunctorRevIso s.inr.toFunctor).symm

/-- `ALGD-C2-PROF-R05` (prose, p.8).
`Φ⟨F, G⟩(a) = G†y(Fa) ≅ Hom_C(G−, Fa)`, naturally in `a`. -/
theorem phiObj_iso (s : Cospan A B) :
    Nonempty (phiObj s ≅ s.inl.toFunctor ⋙ s.inr.toFunctor.toProfunctorRev) :=
  ⟨phiObjIso s⟩

/-- `ALGD-C2-PROF-R04` (prose, p.8).
For a cospan `A →F C ←G B`, `G^* ◇ F_* ≅ (G†y) ∘ F = Φ⟨F, G⟩`: `G^* ◇ F_* = y†(G^*) ∘ y ∘ F` and
`y†(G^*) ∘ y ≅ G^* ≅ G†y` since `y` is fully faithful. -/
theorem profComp_toProfunctor (s : Cospan A B) :
    Nonempty (profComp s.inl.toFunctor.toProfunctor s.inr.toFunctor.toProfunctorRev ≅
      phiObj s) :=
  ⟨isoWhiskerLeft s.inl.toFunctor
      (asIso (yoneda.leftKanExtensionUnit s.inr.toFunctor.toProfunctorRev)).symm ≪≫
    isoWhiskerLeft s.inl.toFunctor (toProfunctorRevIso s.inr.toFunctor)⟩

end Phi

section Collage

variable {A B : Type u} [SmallCategory A] [SmallCategory B]

/-- The objects of the collage `C^P` of `P : A ⇸ B`: `Ob(A) ⊔ Ob(B)`. -/
@[nolint unusedArguments]
def Collage (_P : Profunctor.{u} A B) : Type u := A ⊕ B

variable (P : Profunctor.{u} A B)

namespace Collage

/-- `Hom_{C^P}(u, v)`: `Hom_A`, `Hom_B`, `∅` from `A` to `B`, and `P(b, a)` from `b ∈ B` to
`a ∈ A`. -/
def Hom : Collage P → Collage P → Type u
  | .inl a, .inl a' => a ⟶ a'
  | .inl _, .inr _ => PEmpty
  | .inr b, .inl a => (P.obj a).obj (op b)
  | .inr b, .inr b' => b ⟶ b'

/-- Identities of `C^P`. -/
def id : (X : Collage P) → Hom P X X
  | .inl a => 𝟙 a
  | .inr b => 𝟙 b

/-- Composition in `C^P`: `g ∘ f := P(f, id)(g)` for `f` in `B` and `g ∈ P`, and
`P(id, g)(f)` for `f ∈ P` and `g` in `A`. -/
def comp : {X Y Z : Collage P} → Hom P X Y → Hom P Y Z → Hom P X Z
  | .inl _, .inl _, .inl _, f, g => f ≫ g
  | .inl _, .inl _, .inr _, _, g => g
  | .inl _, .inr _, _, f, _ => PEmpty.elim f
  | .inr _, .inl _, .inl _, f, g => (P.map g).app _ f
  | .inr _, .inl _, .inr _, _, g => PEmpty.elim g
  | .inr _, .inr _, .inl _, f, g => (P.obj _).map f.op g
  | .inr _, .inr _, .inr _, f, g => f ≫ g

instance category : Category (Collage P) where
  Hom := Hom P
  id := id P
  comp := comp P
  id_comp {X Y} f := by
    rcases X with a | b <;> rcases Y with a' | b'
    · exact Category.id_comp (obj := A) f
    · exact PEmpty.elim f
    · change (P.obj a').map (𝟙 b).op f = f
      rw [op_id, (P.obj a').map_id]
      rfl
    · exact Category.id_comp (obj := B) f
  comp_id {X Y} f := by
    rcases X with a | b <;> rcases Y with a' | b'
    · exact Category.comp_id (obj := A) f
    · exact PEmpty.elim f
    · change (P.map (𝟙 a')).app _ f = f
      rw [P.map_id]
      rfl
    · exact Category.comp_id (obj := B) f
  assoc {W X Y Z} f g h := by
    rcases W with a | b <;> rcases X with a₁ | b₁ <;> rcases Y with a₂ | b₂ <;>
      rcases Z with a₃ | b₃ <;>
      try first
      | exact PEmpty.elim f
      | exact PEmpty.elim g
      | exact PEmpty.elim h
      | exact Category.assoc (obj := A) f g h
      | exact Category.assoc (obj := B) f g h
    · exact (ConcreteCategory.congr_hom (congr_app (P.map_comp g h) _) f).symm
    · change (P.map h).app _ ((P.obj a₂).map f.op g) = (P.obj a₃).map f.op ((P.map h).app _ g)
      exact NatTrans.naturality_apply (P.map h) f.op g
    · exact ConcreteCategory.congr_hom ((P.obj a₃).map_comp g.op f.op) h

end Collage

/-- The inclusion `F^P : A → C^P`. -/
@[simps]
def collageInl : A ⥤ Collage P where
  obj := Sum.inl
  map f := f
  map_id _ := rfl
  map_comp _ _ := rfl

/-- The inclusion `G^P : B → C^P`. -/
@[simps]
def collageInr : B ⥤ Collage P where
  obj := Sum.inr
  map f := f
  map_id _ := rfl
  map_comp _ _ := rfl

variable {P} {Q R : Profunctor.{u} A B}

/-- `Σ(θ) : C^P → C^Q` for `θ : P ⇒ Q`: the identity on `A` and `B`, and `θ_{ba}` on `P(b, a)`. -/
def collageMap (θ : P ⟶ Q) : Collage P ⥤ Collage Q where
  obj X := X
  map {X Y} f := match X, Y, f with
    | .inl _, .inl _, f => f
    | .inl _, .inr _, f => f
    | .inr _, .inl _, f => (θ.app _).app _ f
    | .inr _, .inr _, f => f
  map_id X := by rcases X with a | b <;> rfl
  map_comp {X Y Z} f g := by
    rcases X with a | b <;> rcases Y with a₁ | b₁ <;> rcases Z with a₂ | b₂ <;>
      try first
      | exact PEmpty.elim f
      | exact PEmpty.elim g
      | rfl
    · exact ConcreteCategory.congr_hom (congr_app (θ.naturality g) _) f
    · exact NatTrans.naturality_apply (θ.app a₂) f.op g

lemma collageMap_id : collageMap (𝟙 P) = 𝟭 _ :=
  CategoryTheory.Functor.ext (fun _ ↦ rfl) (fun X Y f ↦ by
    erw [eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id]
    rcases X with a | b <;> rcases Y with a' | b' <;> rfl)

lemma collageMap_comp (θ : P ⟶ Q) (σ : Q ⟶ R) :
    collageMap (θ ≫ σ) = collageMap θ ⋙ collageMap σ :=
  CategoryTheory.Functor.ext (fun _ ↦ rfl) (fun X Y f ↦ by
    erw [eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id]
    rcases X with a | b <;> rcases Y with a' | b' <;> rfl)

end Collage

section Sigma

variable {A B : Cat.{u, u}}

/-- `ALGD-C2-PROF-D11` (prose, p.10–11).
For a profunctor `P : A ⇸ B`, the cospan `Σ(P) = (A →F^P C^P ←G^P B)`, where the collage `C^P` has
objects `Ob(A) ⊔ Ob(B)`, morphisms `Hom_A`, `Hom_B`, `∅` from `A` to `B` and `P(b, a)` from `b` to
`a`, with composition through the action of `P` (`Collage.category`), and `F^P`, `G^P` are the
inclusions. -/
def sigmaObj (P : Profunctor.{u} A B) : Cospan A B :=
  BinaryCofan.mk (P := Cat.of (Collage P)) (collageInl P).toCatHom (collageInr P).toCatHom

variable (A B) in
/-- `ALGD-C2-PROF-05` (命題 5, p.11–12).
`Σ : Prof(A, B) → Cospan(A, B)` is a functor: `Σ(θ) : C^P → C^Q` is the functor that is the
identity on `A` and `B` and `θ_{ba}` on `P(b, a)`, and it commutes with the inclusions. -/
def sigmaFunctor : Profunctor.{u} A B ⥤ Cospan A B where
  obj := sigmaObj
  map θ := (cospanHomEquiv _ _).symm ⟨(collageMap θ).toCatHom, rfl, rfl⟩
  map_id P := by
    apply (cospanHomEquiv _ _).injective
    ext1
    exact Cat.Hom.ext (collageMap_id (P := P))
  map_comp θ σ := by
    apply (cospanHomEquiv _ _).injective
    ext1
    exact Cat.Hom.ext (collageMap_comp θ σ)

end Sigma

/-! ## §3 (cont.) `Φ` as a functor and the adjunction `Σ ⊣ Φ` -/

section CollageLift

variable {A B C : Type u} [SmallCategory A] [SmallCategory B] [SmallCategory C]
  (P : Profunctor.{u} A B)

/-- The functor `C^P → C` given by `F : A → C`, `G : B → C` and `θ : P ⇒ Hom_C(G−, F□)`:
`F` on `A`, `G` on `B` and `θ` on `P(b, a)` (the functor `H` in the proof of 命題 6). -/
def collageLift (F : A ⥤ C) (G : B ⥤ C) (θ : P ⟶ F ⋙ G.toProfunctorRev) : Collage P ⥤ C where
  obj X := match X with
    | .inl a => F.obj a
    | .inr b => G.obj b
  map {X Y} f := match X, Y, f with
    | .inl _, .inl _, f => F.map f
    | .inl _, .inr _, f => PEmpty.elim f
    | .inr _, .inl _, f => (θ.app _).app _ f
    | .inr _, .inr _, f => G.map f
  map_id X := by
    rcases X with a | b
    · exact F.map_id a
    · exact G.map_id b
  map_comp {X Y Z} f g := by
    rcases X with a | b <;> rcases Y with a₁ | b₁ <;> rcases Z with a₂ | b₂ <;>
      try first
      | exact PEmpty.elim f
      | exact PEmpty.elim g
      | exact F.map_comp (X := a) f g
      | exact G.map_comp (X := b) f g
    · exact ConcreteCategory.congr_hom (congr_app (θ.naturality g) _) f
    · exact NatTrans.naturality_apply (θ.app a₂) f.op g

/-- The collage's universal property: functors `H : C^P → C` with `H F^P = F` and `H G^P = G`
correspond to natural transformations `P ⇒ Hom_C(G−, F□)`. -/
def collageLiftEquiv (F : A ⥤ C) (G : B ⥤ C) :
    {H : Collage P ⥤ C // collageInl P ⋙ H = F ∧ collageInr P ⋙ H = G} ≃
      (P ⟶ F ⋙ G.toProfunctorRev) where
  toFun H :=
    { app := fun a ↦
        { app := fun b ↦ ↾ fun x ↦ eqToHom (Functor.congr_obj H.2.2 b.unop).symm ≫
            H.1.map (show (collageInr P).obj b.unop ⟶ (collageInl P).obj a from x) ≫
            eqToHom (Functor.congr_obj H.2.1 a)
          naturality := fun b b' h ↦ by
            ext x
            change eqToHom _ ≫ H.1.map ((collageInr P).map h.unop ≫
                (show (collageInr P).obj b.unop ⟶ (collageInl P).obj a from x)) ≫ eqToHom _ =
              G.map h.unop ≫ eqToHom _ ≫
                H.1.map (show (collageInr P).obj b.unop ⟶ (collageInl P).obj a from x) ≫
                eqToHom _
            rw [Functor.congr_hom H.2.2.symm h.unop]
            simp only [Functor.comp_map, Category.assoc, eqToHom_trans_assoc, eqToHom_refl,
              Category.id_comp]
            erw [H.1.map_comp, Category.assoc] }
      naturality := fun a a' g ↦ by
        ext b x
        change eqToHom _ ≫ H.1.map
            ((show (collageInr P).obj b.unop ⟶ (collageInl P).obj a from x) ≫
              (collageInl P).map g) ≫ eqToHom _ =
          (eqToHom _ ≫
            H.1.map (show (collageInr P).obj b.unop ⟶ (collageInl P).obj a from x) ≫
            eqToHom _) ≫ F.map g
        rw [Functor.congr_hom H.2.1.symm g]
        simp only [Functor.comp_map, Category.assoc, eqToHom_trans_assoc, eqToHom_refl,
          Category.id_comp]
        erw [H.1.map_comp, Category.assoc] }
  invFun θ := ⟨collageLift P F G θ, rfl, rfl⟩
  left_inv := by
    rintro ⟨H, h₁, h₂⟩
    subst h₁ h₂
    refine Subtype.ext (CategoryTheory.Functor.ext (fun X ↦ by rcases X with a | b <;> rfl)
      (fun X Y f ↦ ?_))
    rcases X with a | b <;> rcases Y with a' | b'
    · erw [eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id]; rfl
    · exact PEmpty.elim f
    · change 𝟙 _ ≫ H.map f ≫ 𝟙 _ = eqToHom rfl ≫ H.map f ≫ eqToHom rfl
      simp only [eqToHom_refl]
    · erw [eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id]; rfl
  right_inv θ := by
    ext a b x
    change 𝟙 _ ≫ (θ.app a).app b x ≫ 𝟙 _ = (θ.app a).app b x
    rw [Category.id_comp]
    exact Category.comp_id _

end CollageLift

section PhiFunctor

variable {A B : Cat.{u, u}}

/-- `Φ⟨F, G⟩` in the form `Hom_C(G−, F□) = G^* ∘ F`, isomorphic to `(G†y) ∘ F` by R05. -/
abbrev phiHom (s : Cospan A B) : Profunctor.{u} A B :=
  s.inl.toFunctor ⋙ s.inr.toFunctor.toProfunctorRev

/-- `Φ(H) : Hom_C(G−, F□) ⇒ Hom_D(L−, K□)`, `f ↦ H f`, for a morphism `H` of cospans. -/
def phiHomMap {s t : Cospan A B} (H : s ⟶ t) : phiHom s ⟶ phiHom t where
  app a :=
    { app := fun b ↦ ↾ fun f ↦ eqToHom (Functor.congr_obj (inr_comp_hom H) b.unop).symm ≫
        H.hom.toFunctor.map f ≫ eqToHom (Functor.congr_obj (inl_comp_hom H) a)
      naturality := fun b b' h ↦ by
        ext f
        change eqToHom _ ≫ H.hom.toFunctor.map (s.inr.toFunctor.map h.unop ≫ f) ≫ eqToHom _ =
          t.inr.toFunctor.map h.unop ≫ eqToHom _ ≫ H.hom.toFunctor.map f ≫ eqToHom _
        rw [Functor.congr_hom (inr_comp_hom H).symm h.unop]
        simp only [Functor.comp_map, Category.assoc, eqToHom_trans_assoc, eqToHom_refl,
          Category.id_comp]
        erw [H.hom.toFunctor.map_comp, Category.assoc] }
  naturality a a' g := by
    ext b f
    change eqToHom _ ≫ H.hom.toFunctor.map (f ≫ s.inl.toFunctor.map g) ≫ eqToHom _ =
      (eqToHom _ ≫ H.hom.toFunctor.map f ≫ eqToHom _) ≫ t.inl.toFunctor.map g
    rw [Functor.congr_hom (inl_comp_hom H).symm g]
    simp only [Functor.comp_map, Category.assoc, eqToHom_trans_assoc, eqToHom_refl,
      Category.id_comp]
    erw [H.hom.toFunctor.map_comp, Category.assoc]

lemma phiHomMap_id (s : Cospan A B) : phiHomMap (𝟙 s) = 𝟙 (phiHom s) := by
  ext a b f
  change eqToHom _ ≫ (𝟙 s : s ⟶ s).hom.toFunctor.map f ≫ eqToHom _ = f
  erw [eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id]
  rfl

lemma phiHomMap_comp {r s t : Cospan A B} (H : r ⟶ s) (H' : s ⟶ t) :
    phiHomMap (H ≫ H') = phiHomMap H ≫ phiHomMap H' := by
  ext a b f
  change _ = eqToHom _ ≫ H'.hom.toFunctor.map
    (eqToHom _ ≫ H.hom.toFunctor.map f ≫ eqToHom _) ≫ eqToHom _
  rw [H'.hom.toFunctor.map_comp, H'.hom.toFunctor.map_comp]
  erw [eqToHom_map, eqToHom_map]
  simp only [Category.assoc]
  erw [eqToHom_trans_assoc, eqToHom_trans]
  rfl

variable (A B) in
/-- `ALGD-C2-PROF-04` (命題 4, p.8–10).
`Φ : Cospan(A, B) → Prof(A, B)` is a functor. Here `Φ⟨F, G⟩` is taken in the form
`Hom_C(G−, F□)`, which is isomorphic to the source's `(G†y) ∘ F` (R05), and `Φ(H)` acts by
`f ↦ H f`, as the source computes it in the proof of 命題 9. The source's own `Φ`, with
`Φ(H) := τ^H F`, is `phiObjFunctor`, and `phiObjFunctorIso` is the natural isomorphism between the
two. -/
def phiFunctor : Cospan A B ⥤ Profunctor.{u} A B where
  obj := phiHom
  map := phiHomMap
  map_id := phiHomMap_id
  map_comp := phiHomMap_comp

/-- `Hom_{Cospan(A, B)}(Σ(P), ⟨F, G⟩) ≅ Hom_{Prof(A, B)}(P, Φ⟨F, G⟩)`. -/
def sigmaPhiHomEquiv (P : Profunctor.{u} A B) (s : Cospan A B) :
    (sigmaObj P ⟶ s) ≃ (P ⟶ phiHom s) :=
  (cospanHomEquiv _ _).trans <|
    ((Equiv.subtypeEquiv (Functor.equivCatHom _ _).symm (fun h ↦ by
      constructor
      · rintro ⟨h₁, h₂⟩
        exact ⟨congrArg Cat.Hom.toFunctor h₁, congrArg Cat.Hom.toFunctor h₂⟩
      · rintro ⟨h₁, h₂⟩
        exact ⟨Cat.Hom.ext h₁, Cat.Hom.ext h₂⟩))).trans
      (collageLiftEquiv P s.inl.toFunctor s.inr.toFunctor)

variable (A B) in
/-- The adjunction `Σ ⊣ Φ`. -/
def sigmaPhiAdj : sigmaFunctor A B ⊣ phiFunctor A B :=
  Adjunction.mkOfHomEquiv
    { homEquiv := sigmaPhiHomEquiv
      homEquiv_naturality_left_symm := fun {P P' s} θ g ↦ by
        apply (cospanHomEquiv _ _).injective
        ext1
        refine Cat.Hom.ext (CategoryTheory.Functor.ext (fun X ↦ by rcases X with a | b <;> rfl)
          (fun X Y f ↦ ?_))
        rcases X with a | b <;> rcases Y with a' | b' <;>
          first
          | exact PEmpty.elim f
          | (erw [eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id]; rfl)
      homEquiv_naturality_right := fun {P s s'} H H' ↦ by
        ext a b x
        change _ = eqToHom _ ≫ H'.hom.toFunctor.map
          (eqToHom _ ≫ H.hom.toFunctor.map
            (show (collageInr P).obj b.unop ⟶ (collageInl P).obj a from x) ≫ eqToHom _) ≫
          eqToHom _
        rw [H'.hom.toFunctor.map_comp, H'.hom.toFunctor.map_comp]
        erw [eqToHom_map, eqToHom_map]
        simp only [Category.assoc]
        erw [eqToHom_trans_assoc, eqToHom_trans]
        rfl }

/-- `P ≅ Φ(Σ(P))`: `Hom_{C^P}(G^P b, F^P a) = P(b, a)`. -/
@[simps]
def sigmaUnitIso (P : Profunctor.{u} A B) : P ≅ phiHom (sigmaObj P) where
  hom := { app := fun a ↦ { app := fun b ↦ ↾ fun x ↦ x } }
  inv := { app := fun a ↦ { app := fun b ↦ ↾ fun x ↦ x } }

lemma sigmaPhiAdj_unit_app (P : Profunctor.{u} A B) :
    (sigmaPhiAdj A B).unit.app P = (sigmaUnitIso P).hom := by
  ext a b x
  show eqToHom _ ≫ _ ≫ eqToHom _ = _
  erw [eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id]
  rfl

instance : IsIso (sigmaPhiAdj A B).unit := by
  have : ∀ P, IsIso ((sigmaPhiAdj A B).unit.app P) := fun P ↦ by
    rw [sigmaPhiAdj_unit_app]
    exact Iso.isIso_hom (sigmaUnitIso P)
  exact NatIso.isIso_of_isIso_app _

variable (A B) in
/-- `ALGD-C2-PROF-06` (命題 6, p.12–15).
`Σ ⊣ Φ : Prof(A, B) → Cospan(A, B)`, and the unit `η : id ⇒ ΦΣ` is invertible, so
`Φ ∘ Σ ≅ id`. The hom bijection sends a cospan morphism `H : Σ(P) → ⟨F, G⟩` to
`P(b, a) ∋ x ↦ H(x) ∈ Hom_C(Gb, Fa)`, and conversely `θ` to the functor `C^P → C` that is `F` on
`A`, `G` on `B` and `θ` on `P` (`collageLiftEquiv`). The unit is the identity of
`P(b, a) = Hom_{C^P}(b, a)`. -/
theorem sigma_phi_adjunction :
    IsIso (sigmaPhiAdj A B).unit ∧
      Nonempty (sigmaFunctor A B ⋙ phiFunctor A B ≅ 𝟭 (Profunctor.{u} A B)) :=
  ⟨inferInstance, ⟨(asIso (sigmaPhiAdj A B).unit).symm⟩⟩

variable (A B) in
/-- `ALGD-C2-PROF-R06` (prose, p.15).
Since the unit of `Σ ⊣ Φ` is invertible, `Σ : Prof(A, B) → Cospan(A, B)` is fully faithful. -/
def sigmaFullyFaithful : (sigmaFunctor A B).FullyFaithful :=
  (sigmaPhiAdj A B).fullyFaithfulLOfIsIsoUnit

instance : (sigmaFunctor A B).Full := (sigmaFullyFaithful A B).full

instance : (sigmaFunctor A B).Faithful := (sigmaFullyFaithful A B).faithful

end PhiFunctor

/-! ### The source's `τ^H` and `Φ(H) := τ^H F` (命題 4)

For a morphism `H : ⟨F, G⟩ → ⟨K, L⟩` of cospans, the source takes `τ^H : G†y ⇒ (L†y) ∘ H` from the
universal property of `G†y` and sets `Φ(H) := τ^H F` on `Φ⟨F, G⟩ = (G†y) ∘ F`. Under the
isomorphisms of R03 and R05, `τ^H` and `Φ(H)` are `f ↦ H f`. -/

section Tau

variable {A B : Cat.{u, u}} {s t : Cospan A B} (H : s ⟶ t)

/-- The source's `τ^H : G†y ⇒ (L†y) ∘ H` for a morphism `H : ⟨F, G⟩ → ⟨K, L⟩` of cospans
(命題 4, p.8–9). The universal property of the left Kan extension `G†y` induces it from the unit
`y ⇒ (L†y) ∘ L` of `L†y` and the equality `L = H ∘ G`. -/
def tau : s.inr.toFunctor.leftKanExtension yoneda ⟶
    H.hom.toFunctor ⋙ t.inr.toFunctor.leftKanExtension yoneda :=
  (s.inr.toFunctor.leftKanExtension yoneda).descOfIsLeftKanExtension
    (s.inr.toFunctor.leftKanExtensionUnit yoneda) _
    (t.inr.toFunctor.leftKanExtensionUnit yoneda ≫
      whiskerRight (eqToHom (inr_comp_hom H).symm) (t.inr.toFunctor.leftKanExtension yoneda))

/-- The equation that defines `τ^H` (p.9): the unit of `G†y` followed by `τ^H G` is the unit of
`L†y`, up to `L = H ∘ G`. -/
lemma leftKanExtensionUnit_tau :
    s.inr.toFunctor.leftKanExtensionUnit yoneda ≫ whiskerLeft s.inr.toFunctor (tau H) =
      t.inr.toFunctor.leftKanExtensionUnit yoneda ≫
        whiskerRight (eqToHom (inr_comp_hom H).symm) (t.inr.toFunctor.leftKanExtension yoneda) :=
  Functor.descOfIsLeftKanExtension_fac _ _ _ _

/-- `τ^H` is the only transformation that satisfies its defining equation. -/
lemma tau_unique (σ : s.inr.toFunctor.leftKanExtension yoneda ⟶
      H.hom.toFunctor ⋙ t.inr.toFunctor.leftKanExtension yoneda)
    (hσ : s.inr.toFunctor.leftKanExtensionUnit yoneda ≫ whiskerLeft s.inr.toFunctor σ =
      t.inr.toFunctor.leftKanExtensionUnit yoneda ≫
        whiskerRight (eqToHom (inr_comp_hom H).symm)
          (t.inr.toFunctor.leftKanExtension yoneda)) :
    σ = tau H :=
  Functor.hom_ext_of_isLeftKanExtension _ (s.inr.toFunctor.leftKanExtensionUnit yoneda) _ _
    (hσ.trans (leftKanExtensionUnit_tau H).symm)

/-- `τ^id = id` (p.9). The two sides have the same type because `(G†y) ∘ id` is `G†y` by
definition. -/
lemma tau_id (s : Cospan A B) : tau (𝟙 s) = 𝟙 (s.inr.toFunctor.leftKanExtension yoneda) := by
  refine (tau_unique (𝟙 s) _ ?_).symm
  ext b : 2
  simp

/-- `τ^{H'H} = (τ^{H'} H) ∘ τ^H` (p.9–10), by the universal property of `G†y`. -/
lemma tau_comp {r : Cospan A B} (H' : t ⟶ r) :
    tau (H ≫ H') = tau H ≫ whiskerLeft H.hom.toFunctor (tau H') := by
  refine (tau_unique (H ≫ H') _ ?_).symm
  ext b : 2
  have h₁ := congr_app (leftKanExtensionUnit_tau H) b
  have h₂ := congr_app (leftKanExtensionUnit_tau H') b
  simp only [NatTrans.comp_app, whiskerLeft_app, whiskerRight_app, eqToHom_app] at h₁ h₂ ⊢
  rw [reassoc_of% h₁, (tau H').naturality, reassoc_of% h₂, Functor.comp_map,
    ← Functor.map_comp, eqToHom_map, eqToHom_trans]

/-- `τ^H` in the form `Hom_C(G−, c) → Hom_D(L−, Hc)`, `f ↦ H f` (through `H ∘ G = L`). -/
def tauHom :
    s.inr.toFunctor.toProfunctorRev ⟶ H.hom.toFunctor ⋙ t.inr.toFunctor.toProfunctorRev where
  app c :=
    { app := fun b ↦ ↾ fun f ↦ eqToHom (Functor.congr_obj (inr_comp_hom H) b.unop).symm ≫
        H.hom.toFunctor.map f
      naturality := fun b b' h ↦ by
        ext (f : s.inr.toFunctor.obj b.unop ⟶ c)
        change eqToHom _ ≫ H.hom.toFunctor.map (s.inr.toFunctor.map h.unop ≫ f) =
          t.inr.toFunctor.map h.unop ≫ eqToHom _ ≫ H.hom.toFunctor.map f
        rw [Functor.congr_hom (inr_comp_hom H).symm h.unop, H.hom.toFunctor.map_comp]
        simp only [Functor.comp_map, Category.assoc, eqToHom_trans_assoc, eqToHom_refl,
          Category.id_comp] }
  naturality c c' g := by
    ext b (f : s.inr.toFunctor.obj b.unop ⟶ c)
    change eqToHom _ ≫ H.hom.toFunctor.map (f ≫ g) =
      (eqToHom _ ≫ H.hom.toFunctor.map f) ≫ H.hom.toFunctor.map g
    rw [H.hom.toFunctor.map_comp, Category.assoc]

lemma restrictedUnit_tauHom :
    restrictedUnit s.inr.toFunctor ≫ whiskerLeft s.inr.toFunctor (tauHom H) =
      restrictedUnit t.inr.toFunctor ≫
        whiskerRight (eqToHom (inr_comp_hom H).symm) t.inr.toFunctor.toProfunctorRev := by
  ext b b' (g : b'.unop ⟶ b)
  change eqToHom _ ≫ H.hom.toFunctor.map (s.inr.toFunctor.map g) =
    t.inr.toFunctor.map g ≫ (eqToHom (inr_comp_hom H).symm : _ ⟶ _).app b
  rw [Functor.congr_hom (inr_comp_hom H).symm g, eqToHom_app]
  simp only [Functor.comp_map, Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id]

/-- Under the isomorphisms `G^* ≅ G†y` and `L^* ≅ L†y` of R03, `τ^H` is `tauHom H`, `f ↦ H f`:
`tauHom H` satisfies the equation that defines `τ^H`. -/
lemma tau_eq :
    tau H = (toProfunctorRevIso s.inr.toFunctor).inv ≫ tauHom H ≫
      whiskerLeft H.hom.toFunctor (toProfunctorRevIso t.inr.toFunctor).hom := by
  refine (tau_unique H _ ?_).symm
  rw [whiskerLeft_comp, whiskerLeft_comp, leftKanExtensionUnit_toProfunctorRevIso_inv_assoc,
    ← Category.assoc, restrictedUnit_tauHom, Category.assoc]
  conv_rhs => rw [← restrictedUnit_toProfunctorRevIso_hom t.inr.toFunctor, Category.assoc]
  congr 1
  ext b : 2
  exact (toProfunctorRevIso t.inr.toFunctor).hom.naturality _

/-- The source's `Φ(H) := τ^H F : Φ⟨F, G⟩ ⇒ Φ⟨K, L⟩` (命題 4, p.9), with `Φ⟨F, G⟩ = (G†y) ∘ F`
and `H ∘ F = K`. -/
def phiObjMap : phiObj s ⟶ phiObj t :=
  whiskerLeft s.inl.toFunctor (tau H) ≫
    whiskerRight (eqToHom (inl_comp_hom H)) (t.inr.toFunctor.leftKanExtension yoneda)

lemma whiskerLeft_tauHom :
    whiskerLeft s.inl.toFunctor (tauHom H) ≫
      whiskerRight (eqToHom (inl_comp_hom H)) t.inr.toFunctor.toProfunctorRev = phiHomMap H := by
  ext a b (f : s.inr.toFunctor.obj b.unop ⟶ s.inl.toFunctor.obj a)
  change (eqToHom _ ≫ H.hom.toFunctor.map f) ≫ (eqToHom (inl_comp_hom H) : _ ⟶ _).app a =
    eqToHom _ ≫ H.hom.toFunctor.map f ≫ eqToHom _
  rw [eqToHom_app, Category.assoc]

/-- The source's `Φ(H) = τ^H F` agrees with `phiHomMap H`, `f ↦ H f`, after transport along the
isomorphisms `Φ⟨F, G⟩ ≅ Hom_C(G−, F□)` and `Φ⟨K, L⟩ ≅ Hom_D(L−, K□)` of R05. -/
theorem phiObjMap_comp_phiObjIso_hom :
    phiObjMap H ≫ (phiObjIso t).hom = (phiObjIso s).hom ≫ phiHomMap H := by
  have ex : whiskerRight (eqToHom (inl_comp_hom H)) (t.inr.toFunctor.leftKanExtension yoneda) ≫
      whiskerLeft t.inl.toFunctor (toProfunctorRevIso t.inr.toFunctor).inv =
      whiskerLeft s.inl.toFunctor
          (whiskerLeft H.hom.toFunctor (toProfunctorRevIso t.inr.toFunctor).inv) ≫
        whiskerRight (eqToHom (inl_comp_hom H)) t.inr.toFunctor.toProfunctorRev := by
    ext a : 2
    exact (toProfunctorRevIso t.inr.toFunctor).inv.naturality _
  have key : tau H ≫ whiskerLeft H.hom.toFunctor (toProfunctorRevIso t.inr.toFunctor).inv =
      (toProfunctorRevIso s.inr.toFunctor).inv ≫ tauHom H := by
    rw [tau_eq, Category.assoc, Category.assoc, ← whiskerLeft_comp, Iso.hom_inv_id,
      whiskerLeft_id', Category.comp_id]
  change (whiskerLeft s.inl.toFunctor (tau H) ≫
      whiskerRight (eqToHom (inl_comp_hom H)) (t.inr.toFunctor.leftKanExtension yoneda)) ≫
        whiskerLeft t.inl.toFunctor (toProfunctorRevIso t.inr.toFunctor).inv =
      whiskerLeft s.inl.toFunctor (toProfunctorRevIso s.inr.toFunctor).inv ≫ phiHomMap H
  rw [Category.assoc, ex, ← whiskerLeft_comp_assoc, key, whiskerLeft_comp, Category.assoc,
    whiskerLeft_tauHom]

/-- `Φ(id) = id` for the source's `Φ(H) = τ^H F`, from `τ^id = id` (p.9). -/
lemma phiObjMap_id (s : Cospan A B) : phiObjMap (𝟙 s) = 𝟙 (phiObj s) := by
  change whiskerLeft s.inl.toFunctor (tau (𝟙 s)) ≫
    whiskerRight (eqToHom (inl_comp_hom (𝟙 s))) (s.inr.toFunctor.leftKanExtension yoneda) = 𝟙 _
  rw [tau_id]
  ext a : 2
  simp

/-- `Φ(H'H) = Φ(H')Φ(H)` for the source's `Φ(H) = τ^H F`, from `τ^{H'H} = (τ^{H'} H) ∘ τ^H`
(p.10). -/
lemma phiObjMap_comp {r : Cospan A B} (H' : t ⟶ r) :
    phiObjMap (H ≫ H') = phiObjMap H ≫ phiObjMap H' := by
  change whiskerLeft s.inl.toFunctor (tau (H ≫ H')) ≫
      whiskerRight (eqToHom (inl_comp_hom (H ≫ H')))
        (r.inr.toFunctor.leftKanExtension yoneda) =
    (whiskerLeft s.inl.toFunctor (tau H) ≫
      whiskerRight (eqToHom (inl_comp_hom H)) (t.inr.toFunctor.leftKanExtension yoneda)) ≫
    whiskerLeft t.inl.toFunctor (tau H') ≫
      whiskerRight (eqToHom (inl_comp_hom H')) (r.inr.toFunctor.leftKanExtension yoneda)
  rw [tau_comp]
  ext a : 2
  simp only [NatTrans.comp_app, whiskerLeft_app, whiskerRight_app, eqToHom_app, Category.assoc]
  rw [(tau H').naturality_assoc, Functor.comp_map, ← Functor.map_comp]
  simp only [Functor.comp_obj, eqToHom_map, eqToHom_trans]

variable (A B) in
/-- The source's `Φ : Cospan(A, B) → Prof(A, B)` (命題 4, p.8–10), with `Φ⟨F, G⟩ = (G†y) ∘ F` and
`Φ(H) = τ^H F`. As in the source, the functor laws come from `τ^id = id` and
`τ^{H'H} = (τ^{H'} H) ∘ τ^H`. -/
def phiObjFunctor : Cospan A B ⥤ Profunctor.{u} A B where
  obj := phiObj
  map := phiObjMap
  map_id := phiObjMap_id
  map_comp H H' := phiObjMap_comp H H'

variable (A B) in
/-- The source's `Φ` (`phiObjFunctor`) is naturally isomorphic to `phiFunctor`, with the
isomorphisms `Φ⟨F, G⟩ ≅ Hom_C(G−, F□)` of R05 as components. -/
def phiObjFunctorIso : phiObjFunctor A B ≅ phiFunctor A B :=
  NatIso.ofComponents phiObjIso fun H ↦ phiObjMap_comp_phiObjIso_hom H

end Tau


/-! ## §4 `Λ`, `Ψ` and the adjunction `↑ ⊣ ↓` -/

section Lambda

variable {A B : Cat.{u, u}}

variable (A B) in
/-- `ALGD-C2-PROF-D13` (prose, p.17–18).
`Λ := ↓ ∘ Σ : Prof(A, B) → Span(A, B)`; `Λ(P) = (A ←F_P C_P →G_P B)` with `C_P = G^P ↓ F^P`. -/
abbrev lambdaFunctor : Profunctor.{u} A B ⥤ Span A B :=
  sigmaFunctor A B ⋙ commaFunctor A B

/-- `C_P = G^P ↓ F^P`. -/
abbrev CP (P : Profunctor.{u} A B) : Type u := Comma (collageInr P) (collageInl P)

/-- `ALGD-C2-PROF-R08` (prose, p.18), in corrected form.
`C_P` has objects `⟨b, a, f⟩` with `f ∈ P(b, a)`, and a morphism `⟨b, a, f⟩ → ⟨b', a', f'⟩` is a
pair `⟨h : b → b', g : a → a'⟩` with `P(id_b, g)(f) = P(h, id_{a'})(f')`. The source writes
`h : b' → b` and `P(h, g)(f) = f'`, which describes the category of elements of
`P : B^op × A → Set` instead. -/
def cpHomEquiv {P : Profunctor.{u} A B} (X Y : CP P) :
    (X ⟶ Y) ≃ {p : (X.left ⟶ Y.left) × (X.right ⟶ Y.right) //
      (P.map p.2).app (op X.left) X.hom = (P.obj Y.right).map p.1.op Y.hom} where
  toFun f := ⟨(f.left, f.right), f.w.symm⟩
  invFun p := ⟨p.1.1, p.1.2, p.2.symm⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Transformations `P ⇒ Q` correspond to transformations `G^P P₀ ⇒ F^Q P₁` on `C_P`. -/
def cpNatTransEquiv (P Q : Profunctor.{u} A B) :
    (P ⟶ Q) ≃ (Comma.fst (collageInr P) (collageInl P) ⋙ collageInr Q ⟶
      Comma.snd (collageInr P) (collageInl P) ⋙ collageInl Q) where
  toFun θ :=
    { app := fun X ↦ (θ.app X.right).app (op X.left) X.hom
      naturality := fun X Y f ↦ by
        change (Q.obj Y.right).map f.left.op ((θ.app Y.right).app _ Y.hom) =
          (Q.map f.right).app _ ((θ.app X.right).app _ X.hom)
        exact (NatTrans.naturality_apply (θ.app Y.right) f.left.op Y.hom).symm.trans
          ((congrArg (fun x ↦ (θ.app Y.right).app (op X.left) x) f.w).trans
            (ConcreteCategory.congr_hom (congr_app (θ.naturality f.right) _) X.hom)) }
  invFun ν :=
    { app := fun a ↦
        { app := fun b ↦ ↾ fun x ↦ ν.app ⟨b.unop, a, x⟩
          naturality := fun b b' h ↦ by
            ext x
            have := ν.naturality (X := ⟨b'.unop, a, (P.obj a).map h x⟩) (Y := ⟨b.unop, a, x⟩)
              ⟨h.unop, 𝟙 a, by
                change (P.obj a).map h.unop.op x = (P.map (𝟙 a)).app _ ((P.obj a).map h x)
                rw [P.map_id]
                rfl⟩
            change _ = (Q.map (𝟙 a)).app _ _ at this
            rw [Q.map_id] at this
            exact this.symm }
      naturality := fun a a' g ↦ by
        ext b x
        have := ν.naturality (X := ⟨b.unop, a, x⟩) (Y := ⟨b.unop, a', (P.map g).app b x⟩)
          ⟨𝟙 _, g, by
            change (P.obj a').map (𝟙 b.unop).op ((P.map g).app b x) = (P.map g).app b x
            rw [op_id, (P.obj a').map_id]
            rfl⟩
        exact (ConcreteCategory.congr_hom ((Q.obj a').map_id _) _).symm.trans this }
  left_inv _ := rfl
  right_inv _ := rfl

/-- `Hom_{Prof}(P, Q) ≅ Hom_{Span}(Λ(P), Λ(Q))`. -/
def lambdaHomEquiv (P Q : Profunctor.{u} A B) :
    (P ⟶ Q) ≃ ((lambdaFunctor A B).obj P ⟶ (lambdaFunctor A B).obj Q) :=
  (cpNatTransEquiv P Q).trans <|
    (Comma.liftEquiv _ _ _ _).symm.trans <|
      (Equiv.subtypeEquiv (Functor.equivCatHom _ _) (fun H ↦ by
        constructor
        · rintro ⟨h₁, h₂⟩
          exact ⟨Cat.Hom.ext h₂, Cat.Hom.ext h₁⟩
        · rintro ⟨h₁, h₂⟩
          exact ⟨congrArg Cat.Hom.toFunctor h₂, congrArg Cat.Hom.toFunctor h₁⟩)).trans
        (spanHomEquiv ((lambdaFunctor A B).obj P) ((lambdaFunctor A B).obj Q)).symm

lemma lambdaHomEquiv_apply {P Q : Profunctor.{u} A B} (θ : P ⟶ Q) :
    lambdaHomEquiv P Q θ = (lambdaFunctor A B).map θ := by
  apply (spanHomEquiv _ _).injective
  ext1
  refine Cat.Hom.ext (CategoryTheory.Functor.ext (fun X ↦ ?_) (fun X Y f ↦ ?_))
  · refine congrArg (Comma.mk X.left X.right) ?_
    show _ = eqToHom _ ≫ _ ≫ eqToHom _
    erw [eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id]
    rfl
  · refine Comma.hom_ext _ _ ?_ ?_
    · erw [Comma.comp_left, Comma.comp_left]
      erw [Comma.eqToHom_left, Comma.eqToHom_left]
      dsimp [commaMap]
      erw [eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id]
      rfl
    · erw [Comma.comp_right, Comma.comp_right]
      erw [Comma.eqToHom_right, Comma.eqToHom_right]
      dsimp [commaMap]
      erw [eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id]
      rfl

variable (A B) in
/-- `ALGD-C2-PROF-08` (命題 8, p.18–20).
`Λ : Prof(A, B) → Span(A, B)` is fully faithful. A span morphism `Λ(P) → Λ(Q)` is a functor
`C_P → C_Q` over `A` and `B`, hence a transformation assigning to `⟨b, a, f⟩` an element of
`Q(b, a)` (`Comma.liftEquiv`), hence a transformation `P ⇒ Q` (`cpNatTransEquiv`). -/
def lambdaFullyFaithful : (lambdaFunctor A B).FullyFaithful where
  preimage {P Q} f := (lambdaHomEquiv P Q).symm f
  map_preimage {P Q} f := by rw [← lambdaHomEquiv_apply, Equiv.apply_symm_apply]
  preimage_map {P Q} θ := by rw [← lambdaHomEquiv_apply, Equiv.symm_apply_apply]

instance : (lambdaFunctor A B).Full := (lambdaFullyFaithful A B).full

instance : (lambdaFunctor A B).Faithful := (lambdaFullyFaithful A B).faithful

end Lambda

section PhiLambda

variable {A B : Cat.{u, u}}

/-- `C_{Φ⟨F,G⟩} → G ↓ F`, `⟨b, a, f⟩ ↦ ⟨b, a, f⟩`. -/
def cpPhiToComma (s : Cospan A B) : CP (phiHom s) ⥤ Comma s.inr.toFunctor s.inl.toFunctor :=
  Comma.liftFunctor _ _ (Comma.fst _ _) (Comma.snd _ _)
    { app := fun X ↦ X.hom
      naturality := fun _ _ f ↦ f.w }

/-- `G ↓ F → C_{Φ⟨F,G⟩}`, `⟨b, a, f⟩ ↦ ⟨b, a, f⟩`. -/
def commaToCpPhi (s : Cospan A B) : Comma s.inr.toFunctor s.inl.toFunctor ⥤ CP (phiHom s) :=
  Comma.liftFunctor _ _ (Comma.fst _ _) (Comma.snd _ _)
    { app := fun X ↦ X.hom
      naturality := fun _ _ f ↦ f.w }

/-- `Λ(Φ⟨F, G⟩) ≅ ↓⟨F, G⟩`: `C_{Φ⟨F,G⟩}` and `G ↓ F` are isomorphic over `A` and `B`. -/
def phiLambdaIsoApp (s : Cospan A B) :
    (lambdaFunctor A B).obj (phiHom s) ≅ (commaFunctor A B).obj s :=
  Cone.ext
    { hom := (cpPhiToComma s).toCatHom
      inv := (commaToCpPhi s).toCatHom
      hom_inv_id := rfl
      inv_hom_id := rfl }
    (by rintro ⟨⟨⟩⟩ <;> rfl)

variable (A B) in
/-- `ALGD-C2-PROF-09` (命題 9, p.20–21).
`Λ ∘ Φ ≅ ↓`: since `Φ⟨F, G⟩ ≅ Hom_C(G−, F−)`, `C_{Φ⟨F,G⟩} ≅ G ↓ F` (`phiLambdaIsoApp`), and under
this isomorphism `Λ(Φ(H))` is the functor given by `H : Hom_C(Gb, Fa) → Hom_D(Lb, Ka)`. -/
def phiLambdaIso : phiFunctor A B ⋙ lambdaFunctor A B ≅ commaFunctor A B :=
  NatIso.ofComponents phiLambdaIsoApp (fun {s t} H ↦ by
    apply (spanHomEquiv _ _).injective
    ext1
    refine Cat.Hom.ext (CategoryTheory.Functor.ext (fun X ↦ ?_) (fun X Y f ↦ ?_))
    · refine congrArg (Comma.mk X.left X.right) ?_
      show eqToHom _ ≫ _ ≫ eqToHom _ = _
      erw [eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id]
      rfl
    · refine Comma.hom_ext _ _ ?_ ?_
      · erw [Comma.comp_left, Comma.comp_left]
        erw [Comma.eqToHom_left, Comma.eqToHom_left]
        dsimp [commaMap]
        erw [eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id]
        rfl
      · erw [Comma.comp_right, Comma.comp_right]
        erw [Comma.eqToHom_right, Comma.eqToHom_right]
        dsimp [commaMap]
        erw [eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id]
        rfl)

end PhiLambda

section Omega

variable {C : Type u₁} [Category.{v₁} C] {X : Type u₂} [Category.{v₂} X]
  {D : Type u₃} [Category.{v} D] {U : Type u₄} [Category.{v} U]
  (F : C ⥤ D) (G : X ⥤ D) (E : C ⥤ U) (S : X ⥤ U)

/-- `ALGD-C2-PROF-10` (補題 10, p.21–23).
For cospans `X →G D ←F C` and `X →S U ←E C`, with `P₀ : F ↓ G → C` and `P₁ : F ↓ G → X`,
`ω : Hom_{Prof(X, C)}(Hom_D(F−, G□), Hom_U(E−, S□)) ≅ Hom_{U^{F↓G}}(EP₀, SP₁)`, sending `θ` to
`⟨c, x, f⟩ ↦ θ_{x,c}(f)`. It is natural in `S` (`omega_naturality`). The profunctors are
`G ⋙ F^*` and `S ⋙ E^*`. -/
def omega : (G ⋙ F.toProfunctorRev ⟶ S ⋙ E.toProfunctorRev) ≃
    (Comma.fst F G ⋙ E ⟶ Comma.snd F G ⋙ S) where
  toFun θ :=
    { app j := (θ.app j.right).app (op j.left) j.hom
      naturality j j' φ := by
        have h₁ : (θ.app j'.right).app (op j.left) (F.map φ.left ≫ j'.hom) =
            E.map φ.left ≫ (θ.app j'.right).app (op j'.left) j'.hom :=
          NatTrans.naturality_apply (θ.app j'.right) φ.left.op j'.hom
        have h₂ : (θ.app j'.right).app (op j.left) (j.hom ≫ G.map φ.right) =
            (θ.app j.right).app (op j.left) j.hom ≫ S.map φ.right :=
          ConcreteCategory.congr_hom (NatTrans.congr_app (θ.naturality φ.right)
            (op j.left)) j.hom
        change E.map φ.left ≫ (θ.app j'.right).app (op j'.left) j'.hom =
          (θ.app j.right).app (op j.left) j.hom ≫ S.map φ.right
        rw [← h₁, φ.w, h₂] }
  invFun β :=
    { app x :=
        { app c := ↾ fun f ↦ β.app ⟨c.unop, x, f⟩
          naturality c c' g := by
            ext f
            change β.app ⟨c'.unop, x, F.map g.unop ≫ f⟩ = E.map g.unop ≫ β.app ⟨c.unop, x, f⟩
            have := β.naturality (⟨g.unop, 𝟙 x, by simp⟩ :
              (⟨c'.unop, x, F.map g.unop ≫ f⟩ : Comma F G) ⟶ ⟨c.unop, x, f⟩)
            simpa using this.symm }
      naturality x x' v := by
        ext c f
        change β.app ⟨c.unop, x', f ≫ G.map v⟩ = β.app ⟨c.unop, x, f⟩ ≫ S.map v
        have := β.naturality (⟨𝟙 c.unop, v, by simp⟩ :
          (⟨c.unop, x, f⟩ : Comma F G) ⟶ ⟨c.unop, x', f ≫ G.map v⟩)
        simpa using this }
  left_inv θ := rfl
  right_inv β := rfl

/-- `ω` is natural in `S`. -/
lemma omega_naturality {S S' : X ⥤ U} (σ : S ⟶ S')
    (θ : G ⋙ F.toProfunctorRev ⟶ S ⋙ E.toProfunctorRev) :
    omega F G E S' (θ ≫ Functor.whiskerRight σ E.toProfunctorRev) =
      omega F G E S θ ≫ Functor.whiskerLeft (Comma.snd F G) σ :=
  rfl

/-- Natural transformations between functors from the terminal category are their components. -/
def punitNatTransEquiv {V : Type*} [Category V] (P Q : Discrete PUnit.{w + 1} ⥤ V) :
    (P ⟶ Q) ≃ (P.obj ⟨⟨⟩⟩ ⟶ Q.obj ⟨⟨⟩⟩) where
  toFun θ := θ.app ⟨⟨⟩⟩
  invFun f :=
    { app := fun ⟨⟨⟩⟩ ↦ f
      naturality := by
        rintro ⟨⟨⟩⟩ ⟨⟨⟩⟩ g
        obtain rfl : g = 𝟙 _ := Subsingleton.elim _ _
        simp }
  left_inv θ := by ext ⟨⟨⟩⟩; rfl
  right_inv f := rfl

/-- `ALGD-C2-PROF-R09` (prose, p.23).
The case `X := 1` of 補題 10, with `d := G(∗)` and `u := S(∗)`:
`Hom_Ĉ(Hom_D(F−, d), Hom_U(E−, u)) ≅ Hom_{U^{F↓d}}(EP₀, Δu)`, where `F ↓ d` is mathlib's
`CostructuredArrow F d`. The right-hand side is the set of cocones over `EP₀` with vertex `u`,
which is how 「Kan拡張」 characterizes pointwise left Kan extensions. -/
def omegaPoint (d : D) (u : U) :
    (F.toProfunctorRev.obj d ⟶ E.toProfunctorRev.obj u) ≃
      (CostructuredArrow.proj F d ⋙ E ⟶ (Functor.const (CostructuredArrow F d)).obj u) :=
  (punitNatTransEquiv (Functor.fromPUnit.{0} d ⋙ F.toProfunctorRev)
    (Functor.fromPUnit.{0} u ⋙ E.toProfunctorRev)).symm.trans
    (omega F (Functor.fromPUnit.{0} d) E (Functor.fromPUnit.{0} u))

end Omega

section CommaSquare

variable {C : Type u₁} [Category.{v₁} C] {X : Type u₂} [Category.{v₂} X]
  {D : Type u₃} [Category.{v₃} D] (F : C ⥤ D) (G : X ⥤ D)

/-- The comma square `κ : P₀ ⋙ F ⇒ P₁ ⋙ G` of `F ↓ G`. -/
abbrev commaSquare : TwoSquare (Comma.fst F G) (Comma.snd F G) F G := Comma.natTrans F G

/-- For `x ∈ X`, the functor `P₁ ↓ x → F ↓ Gx`, `⟨⟨c, x', f⟩, g⟩ ↦ ⟨c, G(g) ∘ f⟩`, is final:
every object of `d ↓ (P₁ ↓ x → F ↓ Gx)` is joined by a zigzag to `⟨⟨d.left, x, d.hom⟩, id⟩`. -/
instance (x : X) : ((commaSquare F G).costructuredArrowRightwards x).Final := by
  constructor
  intro d
  let A₀ : StructuredArrow d ((commaSquare F G).costructuredArrowRightwards x) :=
    StructuredArrow.mk (Y := CostructuredArrow.mk (Y := (⟨d.left, x, d.hom⟩ : Comma F G)) (𝟙 x))
      (CostructuredArrow.homMk (𝟙 d.left) (by simp))
  have key : ∀ A : StructuredArrow d ((commaSquare F G).costructuredArrowRightwards x),
      Zigzag A A₀ := by
    intro A
    have hw : F.map A.hom.left ≫ A.right.left.hom ≫ G.map A.right.hom = d.hom := A.hom.w
    let A' : StructuredArrow d ((commaSquare F G).costructuredArrowRightwards x) :=
      StructuredArrow.mk (Y := CostructuredArrow.mk
        (Y := (⟨d.left, A.right.left.right, F.map A.hom.left ≫ A.right.left.hom⟩ : Comma F G))
        A.right.hom) (CostructuredArrow.homMk (𝟙 d.left)
          (by rw [F.map_id, Category.id_comp]; exact (Category.assoc _ _ _).trans hw))
    let f : A' ⟶ A := StructuredArrow.homMk
      (CostructuredArrow.homMk ⟨A.hom.left, 𝟙 _, by simp [A']⟩ (Category.id_comp _))
      (by ext; exact Category.id_comp _)
    let g : A' ⟶ A₀ := StructuredArrow.homMk
      (CostructuredArrow.homMk ⟨𝟙 _, A.right.hom, by
        rw [F.map_id, Category.id_comp]; exact hw.symm.trans (Category.assoc _ _ _).symm⟩
        (Category.comp_id _))
      (by ext; exact Category.id_comp _)
    exact (Zigzag.of_inv f).trans (Zigzag.of_hom g)
  have : Nonempty (StructuredArrow d ((commaSquare F G).costructuredArrowRightwards x)) := ⟨A₀⟩
  exact zigzag_isConnected (fun A B ↦ (key A).trans (key B).symm)

/-- Comma squares are Guitart exact. -/
instance : (commaSquare F G).GuitartExact := by
  rw [TwoSquare.guitartExact_iff_final]
  intro x
  infer_instance

end CommaSquare

section PointwiseComma

variable {C : Type u₁} [Category.{v₁} C] {D : Type u₃} [Category.{v₃} D]
  {U : Type u₄} [Category.{v₄} U] {F : C ⥤ D} {E : C ⥤ U} {T : D ⥤ U} (η : E ⟶ F ⋙ T)

/-- For `G : X → D`, the composite `EP₀ ⇒ TFP₀ ⇒ TGP₁` of `η` and `κ`, as an extension of `EP₀`
along `P₁ : F ↓ G → X`. -/
abbrev commaExtension {X : Type u₂} [Category.{v₂} X] (G : X ⥤ D) :
    (Comma.snd F G).LeftExtension (Comma.fst F G ⋙ E) :=
  (LeftExtension.mk T η).compTwoSquare (commaSquare F G)

lemma commaExtension_hom_app {X : Type u₂} [Category.{v₂} X] (G : X ⥤ D) (j : Comma F G) :
    (commaExtension η G).hom.app j = η.app j.left ≫ T.map j.hom := by
  simp

/-- A cocone over `EP₀ : F ↓ d → U`, as a transformation `EP₀ ⇒ ΔsP₁` for `P₁ : F ↓ d → 1`. -/
def coconeCommaPoint (d : D) (s : Cocone (CostructuredArrow.proj F d ⋙ E)) :
    Comma.fst F (Functor.fromPUnit.{w} d) ⋙ E ⟶
      Comma.snd F (Functor.fromPUnit.{w} d) ⋙ Functor.fromPUnit.{w} s.pt where
  app j := s.ι.app (CostructuredArrow.mk j.hom)
  naturality j j' φ := by
    have := s.w (CostructuredArrow.homMk φ.left (by simp) :
      CostructuredArrow.mk j.hom ⟶ CostructuredArrow.mk j'.hom)
    simpa using this

/-- If `T(d)`, with the composite of `κ` and `η`, is a left Kan extension of `EP₀` along
`P₁ : F ↓ d → 1`, then `T` is a pointwise left Kan extension at `d`. -/
def isPointwiseAt_of_commaPoint (d : D)
    [(Functor.fromPUnit.{w} d ⋙ T).IsLeftKanExtension
      (commaExtension η (Functor.fromPUnit.{w} d)).hom] :
    (LeftExtension.mk T η).IsPointwiseLeftKanExtensionAt d where
  desc s := (((Functor.fromPUnit.{w} d ⋙ T).homEquivOfIsLeftKanExtension
    (commaExtension η (Functor.fromPUnit.{w} d)).hom (Functor.fromPUnit.{w} s.pt)).symm
      (coconeCommaPoint d s)).app ⟨⟨⟩⟩
  fac s j := by
    have := NatTrans.congr_app (Equiv.apply_symm_apply
      ((Functor.fromPUnit.{w} d ⋙ T).homEquivOfIsLeftKanExtension
        (commaExtension η (Functor.fromPUnit.{w} d)).hom (Functor.fromPUnit.{w} s.pt))
      (coconeCommaPoint d s)) ⟨j.left, ⟨⟨⟩⟩, j.hom⟩
    rw [Functor.homEquivOfIsLeftKanExtension_apply_app, commaExtension_hom_app] at this
    simp only [coconeCommaPoint, Category.assoc] at this
    exact (Category.assoc _ _ _).trans this
  uniq s m hm := by
    let φ : Functor.fromPUnit.{w} d ⋙ T ⟶ Functor.fromPUnit.{w} s.pt :=
      (punitNatTransEquiv _ _).symm m
    have hφ : (Functor.fromPUnit.{w} d ⋙ T).homEquivOfIsLeftKanExtension
        (commaExtension η (Functor.fromPUnit.{w} d)).hom (Functor.fromPUnit.{w} s.pt) φ =
        coconeCommaPoint d s := by
      ext j
      rw [Functor.homEquivOfIsLeftKanExtension_apply_app, commaExtension_hom_app]
      simpa [φ, punitNatTransEquiv, coconeCommaPoint] using hm (CostructuredArrow.mk j.hom)
    rw [← hφ, Equiv.symm_apply_apply]
    rfl

/-- `ALGD-C2-PROF-11` (命題 11, p.23–24).
`⟨T, η⟩` is a pointwise left Kan extension of `E : C → U` along `F : C → D` if and only if, for
every category `X` and `G : X → D`, the composite of `κ : FP₀ ⇒ GP₁` (from `F ↓ G`) and `η`
exhibits `TG` as a left Kan extension of `EP₀` along `P₁`. The categories `X` range over
`Type w` with `Category.{w}`, for any fixed universe `w`. For `⇒`, comma squares are Guitart
exact, and mathlib's `IsPointwiseLeftKanExtension.compTwoSquare` gives that `TG` is even a
pointwise left Kan extension, for `X` in any universe. For `⇐`, `X := 1` and `G := d` give that
`Td` is the colimit of `EP₀` over `F ↓ d` (`isPointwiseAt_of_commaPoint`). -/
theorem isPointwise_iff_comma :
    Nonempty ((LeftExtension.mk T η).IsPointwiseLeftKanExtension) ↔
      ∀ (X : Type w) [Category.{w} X] (G : X ⥤ D),
        (G ⋙ T).IsLeftKanExtension (commaExtension η G).hom :=
  ⟨fun ⟨h⟩ _ _ G ↦ (h.compTwoSquare (commaSquare F G)).isLeftKanExtension,
    fun h ↦ ⟨fun d ↦
      have := h (Discrete PUnit.{w + 1}) (Functor.fromPUnit.{w} d)
      isPointwiseAt_of_commaPoint η d⟩⟩

end PointwiseComma

section Psi

variable {A B : Cat.{u, u}}

/-- `ALGD-C2-PROF-D12` (prose, p.15).
For a span `A ←F C →G B`, `Ψ⟨F, G⟩ := F†(yG) : A ⇸ B`. -/
def psiObj (t : Span A B) : Profunctor.{u} A B :=
  t.fst.toFunctor.leftKanExtension (t.snd.toFunctor ⋙ yoneda)

/-- `ALGD-C2-PROF-R07` (prose, p.15).
For a span `A ←F C →G B`, `G_* ◇ F^* ≅ F†(yG)`. Here the isomorphism goes through coends:
`G_* ◇ F^* ≅ ∫^c Hom_A(Fc, −) × Hom_B(−, Gc)` (命題 3) `≅ F†(yG)` (`coendKanIso`), instead of the
source's `y†(yG) ∘ F†y ≅ F†(yG)`. -/
def profComp_toProfunctor_iso (t : Span A B) :
    profComp t.fst.toFunctor.toProfunctorRev t.snd.toFunctor.toProfunctor ≅ psiObj t :=
  profCompIsoComp _ _ ≪≫ (coendKanIso t.fst.toFunctor (t.snd.toFunctor ⋙ yoneda)).symm

/-- Transformations `yG ⇒ PF` correspond to transformations `G^P G ⇒ F^P F` (Yoneda). -/
def yonedaCollageEquiv {C : Type u} [SmallCategory C] (F : C ⥤ A) (G : C ⥤ B)
    (P : Profunctor.{u} A B) :
    (G ⋙ yoneda ⟶ F ⋙ P) ≃ (G ⋙ collageInr P ⟶ F ⋙ collageInl P) where
  toFun θ :=
    { app := fun c ↦ yonedaEquiv (θ.app c)
      naturality := fun c c' f ↦
        (yonedaEquiv_naturality (θ.app c') (G.map f)).trans
          ((congrArg yonedaEquiv (θ.naturality f)).trans (yonedaEquiv_comp _ _)) }
  invFun ν :=
    { app := fun c ↦ yonedaEquiv.symm (ν.app c)
      naturality := fun c c' f ↦ yonedaEquiv.injective (by
        change yonedaEquiv (yoneda.map (G.map f) ≫ yonedaEquiv.symm (ν.app c')) =
          yonedaEquiv (yonedaEquiv.symm (ν.app c) ≫ P.map (F.map f))
        rw [← yonedaEquiv_naturality, yonedaEquiv_comp]
        erw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]
        exact ν.naturality f) }
  left_inv θ := by ext c : 2; exact Equiv.symm_apply_apply _ _
  right_inv ν := by ext c; exact Equiv.apply_symm_apply _ _

/-- `Hom_{Prof}(Ψ⟨F, G⟩, P) ≅ Hom_{Span}(⟨F, G⟩, Λ(P))`: by the universal property of `F†(yG)`,
the Yoneda lemma and the strict universal property of `C_P = G^P ↓ F^P`. -/
def psiHomEquiv (t : Span A B) (P : Profunctor.{u} A B) :
    (psiObj t ⟶ P) ≃ (t ⟶ (lambdaFunctor A B).obj P) :=
  (Functor.homEquivOfIsLeftKanExtension _ (t.fst.toFunctor.leftKanExtensionUnit _) P).trans <|
    (yonedaCollageEquiv t.fst.toFunctor t.snd.toFunctor P).trans <|
      (Comma.liftEquiv _ _ _ _).symm.trans <|
        (Equiv.subtypeEquiv (Functor.equivCatHom _ _) (fun H ↦ by
          constructor
          · rintro ⟨h₁, h₂⟩
            exact ⟨Cat.Hom.ext h₂, Cat.Hom.ext h₁⟩
          · rintro ⟨h₁, h₂⟩
            exact ⟨congrArg Cat.Hom.toFunctor h₂, congrArg Cat.Hom.toFunctor h₁⟩)).trans
          (spanHomEquiv t ((lambdaFunctor A B).obj P)).symm

lemma psiHomEquiv_hom (t : Span A B) (P : Profunctor.{u} A B) (h : psiObj t ⟶ P) :
    (psiHomEquiv t P h).hom.toFunctor = Comma.liftFunctor _ _ t.snd.toFunctor t.fst.toFunctor
      (yonedaCollageEquiv t.fst.toFunctor t.snd.toFunctor P
        (t.fst.toFunctor.leftKanExtensionUnit _ ≫ Functor.whiskerLeft _ h)) :=
  rfl

lemma lambdaHomEquiv_hom (P Q : Profunctor.{u} A B) (θ : P ⟶ Q) :
    (lambdaHomEquiv P Q θ).hom.toFunctor =
      Comma.liftFunctor _ _ (Comma.fst _ _) (Comma.snd _ _) (cpNatTransEquiv P Q θ) :=
  rfl

lemma psiHomEquiv_naturality (t : Span A B) (P P' : Profunctor.{u} A B) (g : P ⟶ P')
    (h : psiObj t ⟶ P) :
    psiHomEquiv t P' (h ≫ g) = psiHomEquiv t P h ≫ (lambdaFunctor A B).map g := by
  rw [← lambdaHomEquiv_apply]
  apply (spanHomEquiv _ _).injective
  ext1
  refine Cat.Hom.ext ?_
  change (psiHomEquiv t P' (h ≫ g)).hom.toFunctor =
    (psiHomEquiv t P h).hom.toFunctor ⋙ (lambdaHomEquiv P P' g).hom.toFunctor
  rw [psiHomEquiv_hom, psiHomEquiv_hom, lambdaHomEquiv_hom]
  refine CategoryTheory.Functor.ext (fun c ↦ ?_) (fun c c' f ↦ ?_)
  · refine congrArg (Comma.mk _ _) ?_
    change yonedaEquiv _ = (g.app _).app _ (yonedaEquiv _)
    rw [← yonedaEquiv_comp]
    congr 1
  · refine Comma.hom_ext _ _ ?_ ?_
    · erw [Comma.comp_left, Comma.comp_left, Comma.eqToHom_left, Comma.eqToHom_left]
      erw [eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id]
      rfl
    · erw [Comma.comp_right, Comma.comp_right, Comma.eqToHom_right, Comma.eqToHom_right]
      erw [eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id]
      rfl

variable (A B) in
/-- `ALGD-C2-PROF-07` (命題 7, p.15–17).
`Ψ : Span(A, B) → Prof(A, B)`, `⟨F, G⟩ ↦ F†(yG)`, is a functor. `Ψ(H)` is the transformation
induced by the universal property of the left Kan extension `F†(yG)`; here it is obtained through
the natural bijection `psiHomEquiv`, which is built from that universal property. -/
def psiFunctor : Span A B ⥤ Profunctor.{u} A B :=
  Adjunction.leftAdjointOfEquiv (G := lambdaFunctor A B) psiHomEquiv
    (fun t _ _ g h ↦ psiHomEquiv_naturality t _ _ g h)

variable (A B) in
/-- The adjunction `Ψ ⊣ Λ`. -/
def psiLambdaAdj : psiFunctor A B ⊣ lambdaFunctor A B :=
  Adjunction.adjunctionOfEquivLeft psiHomEquiv
    (fun t _ _ g h ↦ psiHomEquiv_naturality t _ _ g h)

variable (A B) in
/-- `ALGD-C2-PROF-12` (命題 12, p.24–27).
`Ψ ⊣ Λ : Span(A, B) → Prof(A, B)`, and the counit `ε : ΨΛ ⇒ id` is invertible, so
`Ψ ∘ Λ ≅ id`. The counit is invertible because `Λ` is fully faithful (命題 8). -/
theorem psi_lambda_adjunction :
    IsIso (psiLambdaAdj A B).counit ∧
      Nonempty (lambdaFunctor A B ⋙ psiFunctor A B ≅ 𝟭 (Profunctor.{u} A B)) :=
  ⟨inferInstance, ⟨asIso (psiLambdaAdj A B).counit⟩⟩

variable (A B) in
/-- `ALGD-C2-PROF-D14` (prose, p.27).
`↑ := Σ ∘ Ψ : Span(A, B) → Cospan(A, B)`. -/
abbrev upFunctor : Span A B ⥤ Cospan A B := psiFunctor A B ⋙ sigmaFunctor A B

variable (A B) in
/-- `ALGD-C2-PROF-R10` (prose, p.27).
`↑ ⊣ ↓`: composing `Ψ ⊣ Λ` and `Σ ⊣ Φ` gives `ΣΨ ⊣ ΛΦ`, and `ΛΦ ≅ ↓` (命題 9). -/
def upDownAdj : upFunctor A B ⊣ commaFunctor A B :=
  ((psiLambdaAdj A B).comp (sigmaPhiAdj A B)).ofNatIsoRight (phiLambdaIso A B)

variable (A B) in
/-- `ALGD-C2-PROF-13` (定理 13, p.27).
The functor `↓ : Cospan(A, B) → Span(A, B)` has a left adjoint `↑`. -/
theorem commaFunctor_isRightAdjoint : (commaFunctor A B).IsRightAdjoint :=
  ⟨_, ⟨upDownAdj A B⟩⟩

end Psi

section Idempotent

variable {A B : Cat.{u, u}}

lemma upDownAdj_unit_app (x : Span A B) :
    (upDownAdj A B).unit.app x =
      ((psiLambdaAdj A B).unit.app x ≫ (lambdaFunctor A B).map
        ((sigmaPhiAdj A B).unit.app ((psiFunctor A B).obj x))) ≫
        (phiLambdaIso A B).hom.app ((upFunctor A B).obj x) := by
  rw [← Adjunction.homEquiv_id, upDownAdj, Adjunction.homEquiv_ofNatIsoRight_apply,
    Adjunction.homEquiv_id, Adjunction.comp_unit_app]

variable (A B) in
/-- `ALGD-C2-PROF-R11` (prose, p.28).
Since `Λ` and `Σ` are fully faithful, `↑ ⊣ ↓` is idempotent: `↑η` is invertible (condition (1)
of 「随伴関手」 定理 31). `↑η = ΣΨ(η^Ψ) ≫ ΣΨΛ(η^Σ Ψ) ≫ ↑(ΛΦ ≅ ↓)`, where `Ψη^Ψ` is invertible
because the counit of `Ψ ⊣ Λ` is, and `η^Σ` is invertible. -/
theorem upDown_idempotent (x : Span A B) :
    IsIso ((upFunctor A B).map ((upDownAdj A B).unit.app x)) := by
  have h₁ : IsIso ((psiFunctor A B).map ((psiLambdaAdj A B).unit.app x)) :=
    isIso_of_comp_hom_eq_id ((psiLambdaAdj A B).counit.app _)
      ((psiLambdaAdj A B).left_triangle_components x)
  rw [upDownAdj_unit_app, Functor.map_comp, Functor.map_comp]
  have h₂ : IsIso ((upFunctor A B).map ((psiLambdaAdj A B).unit.app x)) :=
    Functor.map_isIso (sigmaFunctor A B) _
  infer_instance

end Idempotent

section CommaCocomma

variable {A B : Cat.{u, u}}

variable (A B) in
/-- `ALGD-C2-PROF-D15` (prose, p.28).
`Comma(A, B) ⊂ Span(A, B)` is the full subcategory of the spans `x` with `↓(z) ≅ x` for some
cospan `z`, and `Cocomma(A, B) ⊂ Cospan(A, B)` (`CocommaSub`) that of the cospans `x` with
`↑(z) ≅ x` for some span `z`: the essential images of `↓` and `↑`. -/
abbrev CommaSub : Type _ := (commaFunctor A B).EssImageSubcategory

variable (A B) in
/-- `Cocomma(A, B)`, the essential image of `↑`. -/
abbrev CocommaSub : Type _ := (upFunctor A B).EssImageSubcategory

/-- Equal properties give equivalent full subcategories. -/
def fullSubcategoryCongr {C : Type*} [Category C] {P Q : ObjectProperty C} (h : P = Q) :
    P.FullSubcategory ≌ Q.FullSubcategory :=
  CategoryTheory.Equivalence.mk (ObjectProperty.ιOfLE h.le) (ObjectProperty.ιOfLE h.ge) (Iso.refl _) (Iso.refl _)

lemma essImage_lambda_eq : (lambdaFunctor A B).essImage = (commaFunctor A B).essImage := by
  funext x
  apply propext
  constructor
  · rintro ⟨P, ⟨e⟩⟩
    exact ⟨(sigmaFunctor A B).obj P, ⟨e⟩⟩
  · rintro ⟨z, ⟨e⟩⟩
    exact ⟨(phiFunctor A B).obj z, ⟨(phiLambdaIso A B).app z ≪≫ e⟩⟩

lemma essImage_sigma_eq : (sigmaFunctor A B).essImage = (upFunctor A B).essImage := by
  funext x
  apply propext
  constructor
  · rintro ⟨P, ⟨e⟩⟩
    exact ⟨(lambdaFunctor A B).obj P,
      ⟨(sigmaFunctor A B).mapIso (asIso ((psiLambdaAdj A B).counit.app P)) ≪≫ e⟩⟩
  · rintro ⟨y, ⟨e⟩⟩
    exact ⟨(psiFunctor A B).obj y, ⟨e⟩⟩

variable (A B) in
/-- `ALGD-C2-PROF-R12` (prose, p.28).
`Comma(A, B) ≃ Prof(A, B) ≃ Cocomma(A, B)`: `Λ` is fully faithful with the same essential image as
`↓` (命題 9), and `Σ` is fully faithful with the same essential image as `↑ = ΣΨ` (the counit of
`Ψ ⊣ Λ` is invertible). -/
theorem comma_prof_cocomma :
    Nonempty (CommaSub A B ≌ Profunctor.{u} A B) ∧
      Nonempty (Profunctor.{u} A B ≌ CocommaSub A B) :=
  ⟨⟨(fullSubcategoryCongr essImage_lambda_eq).symm.trans
      (lambdaFunctor A B).toEssImage.asEquivalence.symm⟩,
    ⟨(sigmaFunctor A B).toEssImage.asEquivalence.trans
      (fullSubcategoryCongr essImage_sigma_eq)⟩⟩

end CommaCocomma

/-! ## Axiom audit

Each verified declaration depends only on `propext`, `Classical.choice` and `Quot.sound`. The
output is pinned with `#guard_msgs`, so `lake build` fails if it changes. -/

/-- info: 'ProjectEpisteme.AlgD.Prof.span_cospan' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms ProjectEpisteme.AlgD.Prof.span_cospan

/-- info: 'ProjectEpisteme.AlgD.Prof.Span' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms ProjectEpisteme.AlgD.Prof.Span

/-- info: 'ProjectEpisteme.AlgD.Prof.Cospan' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms ProjectEpisteme.AlgD.Prof.Cospan

/-- info: 'ProjectEpisteme.AlgD.Prof.spanHomEquiv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms ProjectEpisteme.AlgD.Prof.spanHomEquiv

/-- info: 'ProjectEpisteme.AlgD.Prof.cospanHomEquiv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms ProjectEpisteme.AlgD.Prof.cospanHomEquiv

/-- info: 'ProjectEpisteme.AlgD.Prof.commaSpan' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms ProjectEpisteme.AlgD.Prof.commaSpan

/-- info: 'ProjectEpisteme.AlgD.Prof.commaFunctor' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms ProjectEpisteme.AlgD.Prof.commaFunctor

/-- info: 'ProjectEpisteme.AlgD.Prof.profunctor_def' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms ProjectEpisteme.AlgD.Prof.profunctor_def

/-- info: 'ProjectEpisteme.AlgD.Prof.profEquiv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms ProjectEpisteme.AlgD.Prof.profEquiv

/-- info: 'ProjectEpisteme.AlgD.Prof.profCatEquiv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms ProjectEpisteme.AlgD.Prof.profCatEquiv

/-- info: 'ProjectEpisteme.AlgD.Prof.profComp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms ProjectEpisteme.AlgD.Prof.profComp

/-- info: 'ProjectEpisteme.AlgD.Prof.profunctor_id_def' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms ProjectEpisteme.AlgD.Prof.profunctor_id_def

/-- info: 'ProjectEpisteme.AlgD.Prof.profComp_id' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms ProjectEpisteme.AlgD.Prof.profComp_id

/-- info: 'ProjectEpisteme.AlgD.Prof.toProfunctor_obj_obj' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms ProjectEpisteme.AlgD.Prof.toProfunctor_obj_obj

/-- info: 'ProjectEpisteme.AlgD.Prof.toProfunctorRevIsPointwise' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms ProjectEpisteme.AlgD.Prof.toProfunctorRevIsPointwise

/-- info: 'ProjectEpisteme.AlgD.Prof.toProfunctor_eq_and_toProfunctorRev_iso' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms ProjectEpisteme.AlgD.Prof.toProfunctor_eq_and_toProfunctorRev_iso

/-- info: 'ProjectEpisteme.AlgD.Prof.toProfunctorRevIso' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms ProjectEpisteme.AlgD.Prof.toProfunctorRevIso

/-- info: 'ProjectEpisteme.AlgD.Prof.phiObj' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms ProjectEpisteme.AlgD.Prof.phiObj

/-- info: 'ProjectEpisteme.AlgD.Prof.phiObj_iso' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms ProjectEpisteme.AlgD.Prof.phiObj_iso

/-- info: 'ProjectEpisteme.AlgD.Prof.phiObjIso' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms ProjectEpisteme.AlgD.Prof.phiObjIso

/-- info: 'ProjectEpisteme.AlgD.Prof.profComp_toProfunctor' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms ProjectEpisteme.AlgD.Prof.profComp_toProfunctor

/-- info: 'ProjectEpisteme.AlgD.Prof.Collage.category' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms ProjectEpisteme.AlgD.Prof.Collage.category

/-- info: 'ProjectEpisteme.AlgD.Prof.sigmaObj' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms ProjectEpisteme.AlgD.Prof.sigmaObj

/-- info: 'ProjectEpisteme.AlgD.Prof.sigmaFunctor' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms ProjectEpisteme.AlgD.Prof.sigmaFunctor

/-- info: 'ProjectEpisteme.AlgD.Prof.kappaBar' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms ProjectEpisteme.AlgD.Prof.kappaBar

/-- info: 'ProjectEpisteme.AlgD.Prof.cocomma_universal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms ProjectEpisteme.AlgD.Prof.cocomma_universal

/-- info: 'ProjectEpisteme.AlgD.Prof.phiFunctor' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms ProjectEpisteme.AlgD.Prof.phiFunctor

/-- info: 'ProjectEpisteme.AlgD.Prof.tau' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms ProjectEpisteme.AlgD.Prof.tau

/-- info: 'ProjectEpisteme.AlgD.Prof.leftKanExtensionUnit_tau' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms ProjectEpisteme.AlgD.Prof.leftKanExtensionUnit_tau

/-- info: 'ProjectEpisteme.AlgD.Prof.tau_unique' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms ProjectEpisteme.AlgD.Prof.tau_unique

/-- info: 'ProjectEpisteme.AlgD.Prof.tau_id' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms ProjectEpisteme.AlgD.Prof.tau_id

/-- info: 'ProjectEpisteme.AlgD.Prof.tau_comp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms ProjectEpisteme.AlgD.Prof.tau_comp

/-- info: 'ProjectEpisteme.AlgD.Prof.tau_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms ProjectEpisteme.AlgD.Prof.tau_eq

/-- info: 'ProjectEpisteme.AlgD.Prof.phiObjMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms ProjectEpisteme.AlgD.Prof.phiObjMap

/-- info: 'ProjectEpisteme.AlgD.Prof.phiObjMap_comp_phiObjIso_hom' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms ProjectEpisteme.AlgD.Prof.phiObjMap_comp_phiObjIso_hom

/-- info: 'ProjectEpisteme.AlgD.Prof.phiObjFunctor' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms ProjectEpisteme.AlgD.Prof.phiObjFunctor

/-- info: 'ProjectEpisteme.AlgD.Prof.phiObjFunctorIso' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms ProjectEpisteme.AlgD.Prof.phiObjFunctorIso

/-- info: 'ProjectEpisteme.AlgD.Prof.sigmaPhiAdj' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms ProjectEpisteme.AlgD.Prof.sigmaPhiAdj

/-- info: 'ProjectEpisteme.AlgD.Prof.sigma_phi_adjunction' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms ProjectEpisteme.AlgD.Prof.sigma_phi_adjunction

/-- info: 'ProjectEpisteme.AlgD.Prof.sigmaFullyFaithful' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms ProjectEpisteme.AlgD.Prof.sigmaFullyFaithful

/-- info: 'ProjectEpisteme.AlgD.Prof.lambdaFunctor' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms ProjectEpisteme.AlgD.Prof.lambdaFunctor

/-- info: 'ProjectEpisteme.AlgD.Prof.cpHomEquiv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms ProjectEpisteme.AlgD.Prof.cpHomEquiv

/-- info: 'ProjectEpisteme.AlgD.Prof.lambdaFullyFaithful' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms ProjectEpisteme.AlgD.Prof.lambdaFullyFaithful

/-- info: 'ProjectEpisteme.AlgD.Prof.phiLambdaIso' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms ProjectEpisteme.AlgD.Prof.phiLambdaIso

/-- info: 'ProjectEpisteme.AlgD.Prof.psiObj' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms ProjectEpisteme.AlgD.Prof.psiObj

/-- info: 'ProjectEpisteme.AlgD.Prof.psiFunctor' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms ProjectEpisteme.AlgD.Prof.psiFunctor

/-- info: 'ProjectEpisteme.AlgD.Prof.psiLambdaAdj' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms ProjectEpisteme.AlgD.Prof.psiLambdaAdj

/-- info: 'ProjectEpisteme.AlgD.Prof.psi_lambda_adjunction' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms ProjectEpisteme.AlgD.Prof.psi_lambda_adjunction

/-- info: 'ProjectEpisteme.AlgD.Prof.upFunctor' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms ProjectEpisteme.AlgD.Prof.upFunctor

/-- info: 'ProjectEpisteme.AlgD.Prof.upDownAdj' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms ProjectEpisteme.AlgD.Prof.upDownAdj

/-- info: 'ProjectEpisteme.AlgD.Prof.commaFunctor_isRightAdjoint' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms ProjectEpisteme.AlgD.Prof.commaFunctor_isRightAdjoint

/-- info: 'ProjectEpisteme.AlgD.Prof.upDown_idempotent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms ProjectEpisteme.AlgD.Prof.upDown_idempotent

/-- info: 'ProjectEpisteme.AlgD.Prof.CommaSub' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms ProjectEpisteme.AlgD.Prof.CommaSub

/-- info: 'ProjectEpisteme.AlgD.Prof.CocommaSub' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms ProjectEpisteme.AlgD.Prof.CocommaSub

/-- info: 'ProjectEpisteme.AlgD.Prof.comma_prof_cocomma' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms ProjectEpisteme.AlgD.Prof.comma_prof_cocomma

/-- info: 'ProjectEpisteme.AlgD.Prof.profCompIsoComp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms ProjectEpisteme.AlgD.Prof.profCompIsoComp

/-- info: 'ProjectEpisteme.AlgD.Prof.profComp_toProfunctor_iso' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms ProjectEpisteme.AlgD.Prof.profComp_toProfunctor_iso

/-- info: 'ProjectEpisteme.AlgD.Prof.omega' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms ProjectEpisteme.AlgD.Prof.omega

/-- info: 'ProjectEpisteme.AlgD.Prof.omegaPoint' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms ProjectEpisteme.AlgD.Prof.omegaPoint

/-- info: 'ProjectEpisteme.AlgD.Prof.isPointwise_iff_comma' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms ProjectEpisteme.AlgD.Prof.isPointwise_iff_comma

/-- info: 'ProjectEpisteme.AlgD.Prof.coendIsPointwise' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms ProjectEpisteme.AlgD.Prof.coendIsPointwise

end ProjectEpisteme.AlgD.Prof

end
