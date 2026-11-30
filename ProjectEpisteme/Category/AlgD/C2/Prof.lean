/-
Copyright (c) 2026 Masahiko G. Yamada. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.CategoryTheory.Category.Cat
public import Mathlib.CategoryTheory.Comma.Basic
public import Mathlib.CategoryTheory.Functor.Currying
public import Mathlib.CategoryTheory.Functor.KanExtension.Dense
public import Mathlib.CategoryTheory.Limits.Shapes.BinaryProducts.BinaryProducts
public import Mathlib.CategoryTheory.Limits.Types.Colimits
public import Mathlib.CategoryTheory.Profunctor.Basic

/-!
# alg-d, Chapter 2: ココンマ圏とprofunctor (Cocomma categories and profunctors)

Source: alg-d, 「全ての概念はKan拡張である」, Chapter 2, `profunctor.pdf`
(<https://alg-d.com/math/kan_extension/profunctor.pdf>), printed date 2026-08-13,
SHA-256 `aa3a5613d08d63180c9baef015cad182d98400ff99a92306da084cd4e534fb48`,
retrieved 2026-11-30. Ledger: `docs/ledger/algd/C2-PROF.md`.

This module verifies the first batch of rows: §1 up to 命題 1, the definitions of §2 with the unit
laws, and §3 up to 命題 5. The other rows are listed in the ledger.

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
-/

@[expose] public section

noncomputable section

namespace ProjectEpisteme.AlgD.Prof

open CategoryTheory Limits Functor Opposite

universe v u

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
    ⟨isoWhiskerLeft P (IsDense.leftKanExtensionIso yoneda) ≪≫ P.rightUnitor⟩⟩

end Profunctors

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

/-- `ALGD-C2-PROF-R03` (prose, p.8).
`F_*(c) = y(Fc)`, so `F_* = y ∘ F`, and `F^*(d) ≅ F†y(d)`: `F^*` is the pointwise left Kan
extension of `y` along `F`. -/
theorem toProfunctor_eq_and_toProfunctorRev_iso :
    F.toProfunctor = F ⋙ yoneda ∧ Nonempty (F.toProfunctorRev ≅ F.leftKanExtension yoneda) :=
  ⟨rfl, ⟨Functor.leftKanExtensionUnique _ (restrictedUnit F) _ (F.leftKanExtensionUnit yoneda)⟩⟩

end FunctorProfunctors

section Phi

variable {A B : Cat.{u, u}}

/-- `ALGD-C2-PROF-D10` (prose, p.8).
For a cospan `A →F C ←G B`, `Φ⟨F, G⟩ := (G†y) ∘ F : A ⇸ B`. -/
def phiObj (s : Cospan A B) : Profunctor.{u} A B :=
  s.inl.toFunctor ⋙ s.inr.toFunctor.leftKanExtension yoneda

/-- `ALGD-C2-PROF-R05` (prose, p.8).
`Φ⟨F, G⟩(a) = G†y(Fa) ≅ Hom_C(G−, Fa)`, naturally in `a`. -/
theorem phiObj_iso (s : Cospan A B) :
    Nonempty (phiObj s ≅ s.inl.toFunctor ⋙ s.inr.toFunctor.toProfunctorRev) :=
  ⟨isoWhiskerLeft _ (Functor.leftKanExtensionUnique _ (restrictedUnit s.inr.toFunctor) _
    (s.inr.toFunctor.leftKanExtensionUnit yoneda)).symm⟩

/-- `ALGD-C2-PROF-R04` (prose, p.8).
For a cospan `A →F C ←G B`, `G^* ◇ F_* ≅ (G†y) ∘ F = Φ⟨F, G⟩`: `G^* ◇ F_* = y†(G^*) ∘ y ∘ F` and
`y†(G^*) ∘ y ≅ G^* ≅ G†y` since `y` is fully faithful. -/
theorem profComp_toProfunctor (s : Cospan A B) :
    Nonempty (profComp s.inl.toFunctor.toProfunctor s.inr.toFunctor.toProfunctorRev ≅
      phiObj s) :=
  ⟨isoWhiskerLeft s.inl.toFunctor
      (asIso (yoneda.leftKanExtensionUnit s.inr.toFunctor.toProfunctorRev)).symm ≪≫
    isoWhiskerLeft s.inl.toFunctor (Functor.leftKanExtensionUnique _
      (restrictedUnit s.inr.toFunctor) _ (s.inr.toFunctor.leftKanExtensionUnit yoneda))⟩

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

/-- info: 'ProjectEpisteme.AlgD.Prof.phiObj' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms ProjectEpisteme.AlgD.Prof.phiObj

/-- info: 'ProjectEpisteme.AlgD.Prof.phiObj_iso' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms ProjectEpisteme.AlgD.Prof.phiObj_iso

/-- info: 'ProjectEpisteme.AlgD.Prof.profComp_toProfunctor' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms ProjectEpisteme.AlgD.Prof.profComp_toProfunctor

/-- info: 'ProjectEpisteme.AlgD.Prof.Collage.category' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms ProjectEpisteme.AlgD.Prof.Collage.category

/-- info: 'ProjectEpisteme.AlgD.Prof.sigmaObj' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms ProjectEpisteme.AlgD.Prof.sigmaObj

/-- info: 'ProjectEpisteme.AlgD.Prof.sigmaFunctor' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms ProjectEpisteme.AlgD.Prof.sigmaFunctor

end ProjectEpisteme.AlgD.Prof

end
