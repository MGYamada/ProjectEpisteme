/-
Copyright (c) 2026 Masahiko G. Yamada. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Algebra.Homology.ShortComplex.ShortExact
public import Mathlib.CategoryTheory.Abelian.Exact

/-!
# Exact sequences as the Tôhoku paper states them

Library layer of the Abelian track, phase 3A of the design
(`docs/Project_Episteme_Design.md`, §3).

Source: A. Grothendieck, "Sur quelques points d'algèbre homologique", Tôhoku Math. J. 9 (1957),
§§1.3–1.4, read in M. Barr's English translation, pp. 5–8. Ledger:
`docs/ledger/tohoku/TOHOKU.md`.

The paper defines the image of a morphism `u` as the kernel of its cokernel (§1.3, p. 6) and
calls a pair `A ⟶ B ⟶ C` of morphisms `u`, `v` exact when `Ker v = Im u` as subobjects of `B`
(§1.4, p. 7). mathlib calls a short complex `S` exact when its homology vanishes
(`CategoryTheory.ShortComplex.exact_iff_isZero_homology`), and states the comparison with
subobjects for the categorical image, the smallest subobject through which `S.f` factors
(`CategoryTheory.ShortComplex.exact_iff_image_eq_kernel`). The paper's footnote on p. 6 says
that the two images agree in an abelian category. This file states the comparison with the
image of the paper.

## Main declarations

* `Tohoku.exact_iff_kernelSubobject_cokernel_π_eq`: a short complex `S` in an abelian category
  is exact if and only if the kernel of the cokernel of `S.f` and the kernel of `S.g` are the
  same subobject of `S.X₂`.
* `Tohoku.shortExact_iff_mono_and_isColimit`: `0 ⟶ A′ ⟶ A ⟶ A″ ⟶ 0` is exact if and only if
  the first morphism is a monomorphism and the second is a cokernel of the first (§1.4, p. 8).

## Direction

A short complex `S` has `S.f : S.X₁ ⟶ S.X₂` and `S.g : S.X₂ ⟶ S.X₃`, with `S.f ≫ S.g = 0` in
diagrammatic order. In a short exact sequence `S.X₁` is the paper's `A′`, the subobject, and
`S.X₃` is `A″`, the quotient. `ProjectEpisteme/Abelian/ModuleCatExamples.lean` checks this on
`0 ⟶ ℤ ⟶ ℤ ⟶ ℤ/n ⟶ 0`, whose ends differ.

## Size, choice and computability

The objects and the morphisms of `C` are in separate universes. The statements are
propositions. They use mathlib's chosen kernels and cokernels, so they depend on
`Classical.choice`.
-/

@[expose] public section

namespace ProjectEpisteme.Tohoku

open CategoryTheory Limits

universe v u

variable {C : Type u} [Category.{v} C] [Abelian C]

/-- The image of `S.f`, as the paper defines it, is contained in the kernel of `S.g`, for
every short complex `S` in an abelian category (Tôhoku §§1.3–1.4, pp. 6–7). The image is the
kernel of the cokernel of `S.f`, and the inclusion holds because `S.f ≫ S.g = 0`. -/
theorem kernelSubobject_cokernel_π_le (S : ShortComplex C) :
    kernelSubobject (cokernel.π S.f) ≤ kernelSubobject S.g :=
  le_kernelSubobject _ _ (by
    rw [← cokernel.π_desc S.f S.g S.zero, kernelSubobject_arrow_comp_assoc, zero_comp])

/-- `TOHOKU-C1S4-D03` (Tôhoku §1.4, p. 7, with the image of §1.3, p. 6).
A pair of morphisms `S.f`, `S.g` with `S.f ≫ S.g = 0` in an abelian category is exact, in
mathlib's sense, if and only if `Im S.f = Ker S.g` as subobjects of `S.X₂`, where the image is
the kernel of the cokernel. -/
theorem exact_iff_kernelSubobject_cokernel_π_eq (S : ShortComplex C) :
    S.Exact ↔ kernelSubobject (cokernel.π S.f) = kernelSubobject S.g := by
  rw [S.exact_iff_kernel_ι_comp_cokernel_π_zero]
  constructor
  · intro h
    refine le_antisymm (kernelSubobject_cokernel_π_le S) (le_kernelSubobject _ _ ?_)
    rw [← kernelSubobject_arrow, Category.assoc, h, comp_zero]
  · intro h
    rw [← kernelSubobject_arrow', Category.assoc, ← Subobject.ofLE_arrow h.ge, Category.assoc,
      kernelSubobject_arrow_comp, comp_zero, comp_zero]

/-- `TOHOKU-C1S4-R05` (Tôhoku §1.4, p. 8).
A sequence `0 ⟶ A′ ⟶ A ⟶ A″ ⟶ 0` in an abelian category is exact if and only if the first
morphism is a monomorphism and the second is a cokernel of the first. mathlib's
`ShortComplex.ShortExact` asks for exactness at `A`, a monomorphism and an epimorphism. -/
theorem shortExact_iff_mono_and_isColimit (S : ShortComplex C) :
    S.ShortExact ↔ Mono S.f ∧ Nonempty (IsColimit (CokernelCofork.ofπ S.g S.zero)) := by
  constructor
  · intro hS
    exact ⟨hS.mono_f, ⟨hS.gIsCokernel⟩⟩
  · rintro ⟨hf, hg⟩
    obtain ⟨hS, _⟩ := S.exact_and_epi_g_iff_g_is_cokernel.2 hg
    exact { exact := hS }

end ProjectEpisteme.Tohoku
