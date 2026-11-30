/-
Copyright (c) 2026 Masahiko G. Yamada. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.CategoryTheory.PathCategory.Basic

/-!
# alg-d, Chapter 0: 可換図式について (On commutative diagrams)

Source: alg-d, 「全ての概念はKan拡張である」, Chapter 0, `commutative_diagram.pdf`
(<https://alg-d.com/math/kan_extension/commutative_diagram.pdf>), printed date 2026-06-30,
SHA-256 `ebde6b7a4d02777c385bd1ba2f533274e9d30e2f921e7daaa329abf84c66fb5b`,
retrieved 2026-11-26. Ledger: `docs/ledger/algd/C0-CDIAG.md`.

## Conventions

* A diagram in `C` (a picture of objects and arrows) is a prefunctor `D : J ⥤q C` from a quiver
  `J`: the vertices of the picture are `J`, its arrows are the arrows of `J`.
* A path along the arrows is a `Quiver.Path`, and the composite of the morphisms on it is
  `composePath (D.mapPath p)`. The source composes as `g ∘ f`, mathlib as `f ≫ g`.
* The specific pictures (1), the triangle and (2) are quivers with one constructor per arrow.
  Their commutativity is reduced to a few equations by `isCommutative_of_canon`: a choice of one
  composite for each pair of connected vertices that every arrow respects.
-/

@[expose] public section

namespace ProjectEpisteme.AlgD.CommDiagram

open CategoryTheory

universe w v u

variable {C : Type u} [Category.{v} C]

/-- `ALGD-C0-CDIAG-D01` (prose, p.1).
A diagram in `C`: a picture whose vertices are objects of `C` and whose arrows are morphisms of
`C`, that is, a prefunctor from a quiver `J` (the picture) to `C`. -/
abbrev Diagram (J : Type w) [Quiver.{w} J] (C : Type u) [Category.{v} C] :=
  J ⥤q C

/-- `ALGD-C0-CDIAG-D02` (定義, p.1).
A diagram is commutative when, for any two vertices `a` and `b`, composing the morphisms along any
two directed paths from `a` to `b` gives the same morphism. -/
def IsCommutative {J : Type w} [Quiver.{w} J] (D : Diagram J C) : Prop :=
  ∀ ⦃a b : J⦄ (p q : Quiver.Path a b), composePath (D.mapPath p) = composePath (D.mapPath q)

/-- A diagram commutes if each pair of connected vertices has a chosen composite that every arrow
respects: then every path composes to the chosen composite. -/
theorem isCommutative_of_canon {J : Type w} [Quiver.{w} J] (D : Diagram J C)
    (R : J → J → Prop) (canon : ∀ x y, R x y → (D.obj x ⟶ D.obj y))
    (hrefl : ∀ x, ∃ h : R x x, canon x x h = 𝟙 _)
    (hstep : ∀ x z y (e : z ⟶ y) (h : R x z), ∃ h' : R x y, canon x z h ≫ D.map e = canon x y h') :
    IsCommutative D := by
  have key : ∀ {x y : J} (p : Quiver.Path x y), ∃ h : R x y,
      composePath (D.mapPath p) = canon x y h := by
    intro x y p
    induction p with
    | nil =>
      obtain ⟨h, hh⟩ := hrefl x
      exact ⟨h, hh.symm⟩
    | cons p e ih =>
      obtain ⟨h, hh⟩ := ih
      obtain ⟨h', hh'⟩ := hstep _ _ _ e h
      refine ⟨h', ?_⟩
      rw [Prefunctor.mapPath_cons, composePath_cons, hh, hh']
  intro a b p q
  obtain ⟨h₁, hp⟩ := key p
  obtain ⟨h₂, hq⟩ := key q
  rw [hp, hq]

/-! ## The square (1) -/

/-- The vertices of the square (1). -/
inductive SqObj
  | a | b | c | d

/-- The arrows `f : a → b`, `g : b → d`, `h : a → c`, `k : c → d` of the square (1). -/
inductive SqArr : SqObj → SqObj → Type
  | f : SqArr .a .b
  | g : SqArr .b .d
  | h : SqArr .a .c
  | k : SqArr .c .d

instance : Quiver.{0} SqObj :=
  ⟨SqArr⟩

/-- The square (1) in `C`. -/
def square {a b c d : C} (f : a ⟶ b) (g : b ⟶ d) (h : a ⟶ c) (k : c ⟶ d) : Diagram SqObj C where
  obj
    | .a => a | .b => b | .c => c | .d => d
  map
    | .f => f | .g => g | .h => h | .k => k

/-- Which vertices of (1) are connected by a path. -/
def sqReach : SqObj → SqObj → Prop
  | .a, _ => True
  | .b, .b => True | .b, .d => True
  | .c, .c => True | .c, .d => True
  | .d, .d => True
  | _, _ => False

/-- `ALGD-C0-CDIAG-01` (図式 (1), p.2).
The square (1) with `f : a → b`, `g : b → d`, `h : a → c`, `k : c → d` commutes if and only if
`g ∘ f = k ∘ h`; the other pairs of vertices give no condition. -/
theorem square_isCommutative_iff {a b c d : C} (f : a ⟶ b) (g : b ⟶ d) (h : a ⟶ c)
    (k : c ⟶ d) : IsCommutative (square f g h k) ↔ f ≫ g = h ≫ k := by
  constructor
  · intro H
    simpa [square] using H (((Quiver.Path.nil.cons SqArr.f).cons SqArr.g : Quiver.Path SqObj.a _))
      ((Quiver.Path.nil.cons SqArr.h).cons SqArr.k)
  · intro H
    refine isCommutative_of_canon _ sqReach
      (fun x y _ ↦ match x, y with
        | .a, .a => 𝟙 a | .a, .b => f | .a, .c => h | .a, .d => f ≫ g
        | .b, .b => 𝟙 b | .b, .d => g | .c, .c => 𝟙 c | .c, .d => k | .d, .d => 𝟙 d
        | .b, .a => by contradiction | .b, .c => by contradiction
        | .c, .a => by contradiction | .c, .b => by contradiction
        | .d, .a => by contradiction | .d, .b => by contradiction | .d, .c => by contradiction)
      (fun x ↦ by cases x <;> exact ⟨trivial, rfl⟩) ?_
    intro x z y e hxz
    cases e <;> cases x <;> first
      | exact hxz.elim
      | exact ⟨trivial, by simp [square, H]⟩

/-! ## The triangle -/

/-- The vertices of the triangle. -/
inductive TriObj
  | a | b | c

/-- The arrows `f : a → b`, `g : b → c`, `h : a → c` of the triangle. -/
inductive TriArr : TriObj → TriObj → Type
  | f : TriArr .a .b
  | g : TriArr .b .c
  | h : TriArr .a .c

instance : Quiver.{0} TriObj :=
  ⟨TriArr⟩

/-- The triangle in `C`. -/
def triangle {a b c : C} (f : a ⟶ b) (g : b ⟶ c) (h : a ⟶ c) : Diagram TriObj C where
  obj
    | .a => a | .b => b | .c => c
  map
    | .f => f | .g => g | .h => h

/-- Which vertices of the triangle are connected by a path. -/
def triReach : TriObj → TriObj → Prop
  | .a, _ => True
  | .b, .b => True | .b, .c => True
  | .c, .c => True
  | _, _ => False

/-- `ALGD-C0-CDIAG-R01` (prose, p.2).
The triangle with `f : a → b`, `g : b → c`, `h : a → c` commutes if and only if `g ∘ f = h`. -/
theorem triangle_isCommutative_iff {a b c : C} (f : a ⟶ b) (g : b ⟶ c) (h : a ⟶ c) :
    IsCommutative (triangle f g h) ↔ f ≫ g = h := by
  constructor
  · intro H
    simpa [triangle] using
      H (((Quiver.Path.nil.cons TriArr.f).cons TriArr.g : Quiver.Path TriObj.a _))
        (Quiver.Path.nil.cons TriArr.h)
  · intro H
    refine isCommutative_of_canon _ triReach
      (fun x y _ ↦ match x, y with
        | .a, .a => 𝟙 a | .a, .b => f | .a, .c => h
        | .b, .b => 𝟙 b | .b, .c => g | .c, .c => 𝟙 c
        | .b, .a => by contradiction | .c, .a => by contradiction
        | .c, .b => by contradiction)
      (fun x ↦ by cases x <;> exact ⟨trivial, rfl⟩) ?_
    intro x z y e hxz
    cases e <;> cases x <;> first
      | exact hxz.elim
      | exact ⟨trivial, by simp [triangle, H]⟩

/-! ## The diagram (2) -/

/-- The vertices `a₀, …, a₆` of the diagram (2). -/
inductive HexObj
  | a0 | a1 | a2 | a3 | a4 | a5 | a6

/-- The arrows of the diagram (2): `f₀ : a₀ → a₁`, `f₁ : a₀ → a₂`, `g₀ : a₁ → a₃`, `g₁ : a₂ → a₃`,
`l₀ : a₁ → a₄`, `h₀ : a₃ → a₄`, `h₁ : a₃ → a₅`, `l₁ : a₂ → a₅`, `k₀ : a₄ → a₆`, `k₁ : a₅ → a₆`. -/
inductive HexArr : HexObj → HexObj → Type
  | f0 : HexArr .a0 .a1
  | f1 : HexArr .a0 .a2
  | g0 : HexArr .a1 .a3
  | g1 : HexArr .a2 .a3
  | l0 : HexArr .a1 .a4
  | h0 : HexArr .a3 .a4
  | h1 : HexArr .a3 .a5
  | l1 : HexArr .a2 .a5
  | k0 : HexArr .a4 .a6
  | k1 : HexArr .a5 .a6

instance : Quiver.{0} HexObj :=
  ⟨HexArr⟩

section Hex

variable {a₀ a₁ a₂ a₃ a₄ a₅ a₆ : C} (f₀ : a₀ ⟶ a₁) (f₁ : a₀ ⟶ a₂) (g₀ : a₁ ⟶ a₃)
  (g₁ : a₂ ⟶ a₃) (l₀ : a₁ ⟶ a₄) (h₀ : a₃ ⟶ a₄) (h₁ : a₃ ⟶ a₅) (l₁ : a₂ ⟶ a₅) (k₀ : a₄ ⟶ a₆)
  (k₁ : a₅ ⟶ a₆)

/-- The diagram (2) in `C`. -/
def hexagon : Diagram HexObj C where
  obj
    | .a0 => a₀ | .a1 => a₁ | .a2 => a₂ | .a3 => a₃ | .a4 => a₄ | .a5 => a₅ | .a6 => a₆
  map
    | .f0 => f₀ | .f1 => f₁ | .g0 => g₀ | .g1 => g₁ | .l0 => l₀ | .h0 => h₀ | .h1 => h₁
    | .l1 => l₁ | .k0 => k₀ | .k1 => k₁

/-- Which vertices of (2) are connected by a path. -/
def hexReach : HexObj → HexObj → Prop
  | .a0, _ => True
  | .a1, .a1 => True | .a1, .a3 => True | .a1, .a4 => True | .a1, .a5 => True
  | .a1, .a6 => True
  | .a2, .a2 => True | .a2, .a3 => True | .a2, .a4 => True | .a2, .a5 => True
  | .a2, .a6 => True
  | .a3, .a3 => True | .a3, .a4 => True | .a3, .a5 => True | .a3, .a6 => True
  | .a4, .a4 => True | .a4, .a6 => True
  | .a5, .a5 => True | .a5, .a6 => True
  | .a6, .a6 => True
  | _, _ => False

/-- One composite for each pair of connected vertices of (2). -/
def hexCanon : ∀ x y, hexReach x y →
    ((hexagon f₀ f₁ g₀ g₁ l₀ h₀ h₁ l₁ k₀ k₁).obj x ⟶ (hexagon f₀ f₁ g₀ g₁ l₀ h₀ h₁ l₁ k₀ k₁).obj y)
  | .a0, .a0, _ => 𝟙 _ | .a0, .a1, _ => f₀ | .a0, .a2, _ => f₁ | .a0, .a3, _ => f₀ ≫ g₀
  | .a0, .a4, _ => f₀ ≫ g₀ ≫ h₀ | .a0, .a5, _ => f₀ ≫ g₀ ≫ h₁
  | .a0, .a6, _ => f₀ ≫ g₀ ≫ h₀ ≫ k₀
  | .a1, .a1, _ => 𝟙 _ | .a1, .a3, _ => g₀ | .a1, .a4, _ => g₀ ≫ h₀ | .a1, .a5, _ => g₀ ≫ h₁
  | .a1, .a6, _ => g₀ ≫ h₀ ≫ k₀
  | .a2, .a2, _ => 𝟙 _ | .a2, .a3, _ => g₁ | .a2, .a4, _ => g₁ ≫ h₀ | .a2, .a5, _ => g₁ ≫ h₁
  | .a2, .a6, _ => g₁ ≫ h₀ ≫ k₀
  | .a3, .a3, _ => 𝟙 _ | .a3, .a4, _ => h₀ | .a3, .a5, _ => h₁ | .a3, .a6, _ => h₀ ≫ k₀
  | .a4, .a4, _ => 𝟙 _ | .a4, .a6, _ => k₀
  | .a5, .a5, _ => 𝟙 _ | .a5, .a6, _ => k₁
  | .a6, .a6, _ => 𝟙 _
  | .a1, .a0, h | .a1, .a2, h | .a2, .a0, h | .a2, .a1, h | .a3, .a0, h | .a3, .a1, h
  | .a3, .a2, h | .a4, .a0, h | .a4, .a1, h | .a4, .a2, h | .a4, .a3, h | .a4, .a5, h
  | .a5, .a0, h | .a5, .a1, h | .a5, .a2, h | .a5, .a3, h | .a5, .a4, h | .a6, .a0, h
  | .a6, .a1, h | .a6, .a2, h | .a6, .a3, h | .a6, .a4, h | .a6, .a5, h => h.elim

/-- `ALGD-C0-CDIAG-02` (図式 (2), p.2).
The diagram (2) commutes if and only if `g₀ ∘ f₀ = g₁ ∘ f₁`, `h₀ ∘ g₀ = l₀`, `h₁ ∘ g₁ = l₁` and
`k₀ ∘ h₀ = k₁ ∘ h₁`, that is, if and only if its left and right squares and its upper and lower
fans commute; the other path equations, such as `(a₀, a₄)`, follow from these four. -/
theorem hexagon_isCommutative_iff :
    IsCommutative (hexagon f₀ f₁ g₀ g₁ l₀ h₀ h₁ l₁ k₀ k₁) ↔
      f₀ ≫ g₀ = f₁ ≫ g₁ ∧ g₀ ≫ h₀ = l₀ ∧ g₁ ≫ h₁ = l₁ ∧ h₀ ≫ k₀ = h₁ ≫ k₁ := by
  constructor
  · intro H
    refine ⟨?_, ?_, ?_, ?_⟩
    · simpa [hexagon] using
        H (((Quiver.Path.nil.cons HexArr.f0).cons HexArr.g0 : Quiver.Path HexObj.a0 _))
          ((Quiver.Path.nil.cons HexArr.f1).cons HexArr.g1)
    · simpa [hexagon] using
        H (((Quiver.Path.nil.cons HexArr.g0).cons HexArr.h0 : Quiver.Path HexObj.a1 _))
          (Quiver.Path.nil.cons HexArr.l0)
    · simpa [hexagon] using
        H (((Quiver.Path.nil.cons HexArr.g1).cons HexArr.h1 : Quiver.Path HexObj.a2 _))
          (Quiver.Path.nil.cons HexArr.l1)
    · simpa [hexagon] using
        H (((Quiver.Path.nil.cons HexArr.h0).cons HexArr.k0 : Quiver.Path HexObj.a3 _))
          ((Quiver.Path.nil.cons HexArr.h1).cons HexArr.k1)
  · rintro ⟨hL, rfl, rfl, hR⟩
    have hL' : ∀ {Z : C} (x : a₃ ⟶ Z), f₁ ≫ g₁ ≫ x = f₀ ≫ g₀ ≫ x := fun x ↦ by
      rw [← Category.assoc, ← hL, Category.assoc]
    refine isCommutative_of_canon _ hexReach (hexCanon f₀ f₁ g₀ g₁ _ h₀ h₁ _ k₀ k₁)
      (fun x ↦ by cases x <;> exact ⟨trivial, rfl⟩) ?_
    intro x z y e hxz
    cases e <;> cases x <;> first
      | exact hxz.elim
      | exact ⟨trivial, by simp [hexagon, hexCanon, hL', hL.symm, hR.symm, Category.assoc]⟩

end Hex

/-- `ALGD-C0-CDIAG-03` (命題 3, p.4).
Let `f : a → b`, `p : b → u`, `h : a → c`, `g : b → d`, `q : u → v`, `k : c → d`, `r : d → v`.
If the left square commutes (`g ∘ f = k ∘ h`), the outer rectangle commutes
(`q ∘ p ∘ f = r ∘ k ∘ h`) and `f` is an isomorphism, then the right square commutes
(`q ∘ p = r ∘ g`). -/
theorem right_square_commutes {a b c d u v : C} (f : a ⟶ b) (p : b ⟶ u) (h : a ⟶ c) (g : b ⟶ d)
    (q : u ⟶ v) (k : c ⟶ d) (r : d ⟶ v) (hl : f ≫ g = h ≫ k) (ho : f ≫ p ≫ q = h ≫ k ≫ r)
    [IsIso f] : p ≫ q = g ≫ r := by
  rw [← cancel_epi f, ho, ← Category.assoc, ← hl, Category.assoc]

/-! ## Axiom audit

Each verified declaration must depend only on Lean's standard axioms. The expected
output is pinned with `#guard_msgs`, so `lake build` fails if it changes. -/

/-- info: 'ProjectEpisteme.AlgD.CommDiagram.Diagram' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms Diagram

/-- info: 'ProjectEpisteme.AlgD.CommDiagram.IsCommutative' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms IsCommutative

/-- info: 'ProjectEpisteme.AlgD.CommDiagram.square_isCommutative_iff' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms square_isCommutative_iff

/-- info: 'ProjectEpisteme.AlgD.CommDiagram.triangle_isCommutative_iff' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms triangle_isCommutative_iff

/-- info: 'ProjectEpisteme.AlgD.CommDiagram.hexagon_isCommutative_iff' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms hexagon_isCommutative_iff

/-- info: 'ProjectEpisteme.AlgD.CommDiagram.right_square_commutes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms right_square_commutes

/-- info: 'ProjectEpisteme.AlgD.CommDiagram.isCommutative_of_canon' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms isCommutative_of_canon

end ProjectEpisteme.AlgD.CommDiagram
