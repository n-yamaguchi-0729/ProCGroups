/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.Abelian.FirstAbelianCovers
public import Mathlib.GroupTheory.GroupAction.Transitive

/-!
# Arithmetic kernels of actual first-layer covers

The arithmetic preimage of a first-layer cover carries the restriction of the
original arithmetic map. Its literal kernel is the previously defined
geometric cover subgroup. A section contained in the first-layer cover proves
that the restricted arithmetic map is surjective.

For the corresponding finite fiber, a transitive arithmetic action remains
transitive under the geometric kernel whenever the point stabilizer maps onto
the arithmetic group. This supplies the group-theoretic connectedness argument
without assuming geometric connectedness of the cover.
-/

@[expose] public section

noncomputable section

namespace MulAction

universe u v w

/-- An arithmetic-transitive fiber is geometric-transitive when its point
stabilizer maps onto the arithmetic quotient. -/
theorem isPretransitive_ker_of_surjective_stabilizer
    {P : Type u} {Γ : Type v} {X : Type w}
    [Group P] [Group Γ] [MulAction P X] [IsPretransitive P X]
    (π : P →* Γ) (x₀ : X)
    (hπ : Function.Surjective (π.comp (stabilizer P x₀).subtype)) :
    IsPretransitive π.ker X := by
  apply IsPretransitive.of_orbit (x₀ := x₀)
  intro x
  obtain ⟨g, hg⟩ := exists_smul_eq P x₀ x
  obtain ⟨h, hh⟩ := hπ (π g)
  have hk : g * (h : P)⁻¹ ∈ π.ker := by
    change π (g * (h : P)⁻¹) = 1
    change π (h : P) = π g at hh
    rw [map_mul, map_inv, hh, mul_inv_cancel]
  refine ⟨⟨g * (h : P)⁻¹, hk⟩, ?_⟩
  change (g * (h : P)⁻¹) • x₀ = x
  have hfix : (h : P)⁻¹ • x₀ = x₀ := (stabilizer P x₀).inv_mem h.property
  rw [mul_smul, hfix, hg]

end MulAction

namespace ProCGroups.Abelian

universe u v

variable {P : Type u} [Group P] [TopologicalSpace P] [IsTopologicalGroup P]

/-- The original arithmetic covering subgroup over a first-layer cover. -/
def firstCoverArithmeticSubgroup (D : Subgroup P) [D.Normal]
    (H : OpenSubgroup (ArithmeticFirstQuotient D)) : OpenSubgroup P :=
  H.comap (arithmeticFirstMk D).toMonoidHom (arithmeticFirstMk D).continuous_toFun

variable {Γ : Type v} [Group Γ] [TopologicalSpace Γ]
variable (π : P →ₜ* Γ)
variable (H : OpenSubgroup (ArithmeticFirstQuotient π.toMonoidHom.ker))

/-- The arithmetic map of the original cover is the restriction of the original map. -/
def firstCoverArithmeticProjection :
    firstCoverArithmeticSubgroup π.toMonoidHom.ker H →ₜ* Γ :=
  π.comp
    { toMonoidHom := (firstCoverArithmeticSubgroup π.toMonoidHom.ker H).toSubgroup.subtype
      continuous_toFun := continuous_subtype_val }

/-- The covering projection retains every original arithmetic value. -/
@[simp] theorem firstCoverArithmeticProjection_apply
    (g : firstCoverArithmeticSubgroup π.toMonoidHom.ker H) :
    firstCoverArithmeticProjection π H g = π (g : P) := rfl

/-- The geometric group of the original arithmetic cover is its literal kernel.
Both maps retain the original element of the ambient arithmetic group. -/
def firstCoverKernelEquiv :
    (firstCoverArithmeticProjection π H).toMonoidHom.ker ≃ₜ*
      firstCoverGeometricSubgroup π.toMonoidHom.ker H where
  toFun n := ⟨⟨n.val.val, n.property⟩, n.val.property⟩
  invFun n := ⟨⟨n.val.val, n.property⟩, n.val.property⟩
  left_inv _ := Subtype.ext (Subtype.ext rfl)
  right_inv _ := Subtype.ext (Subtype.ext rfl)
  map_mul' _ _ := Subtype.ext (Subtype.ext rfl)
  continuous_toFun :=
    ((continuous_subtype_val.comp continuous_subtype_val).subtype_mk
      (fun n => n.property)).subtype_mk (fun n => n.val.property)
  continuous_invFun :=
    ((continuous_subtype_val.comp continuous_subtype_val).subtype_mk
      (fun n => n.property)).subtype_mk (fun n => n.val.property)

/-- The kernel identification commutes with the original subgroup inclusions. -/
@[simp] theorem firstCoverKernelEquiv_coe
    (n : (firstCoverArithmeticProjection π H).toMonoidHom.ker) :
    ((firstCoverKernelEquiv π H n).val : P) = (n.val : P) := rfl

/-- Containing an actual section makes the original covering arithmetic map surjective. -/
theorem firstCoverArithmeticProjection_surjective_of_section
    (s : Γ →* ArithmeticFirstQuotient π.toMonoidHom.ker)
    (hs : ∀ γ, arithmeticFirstProjection π (s γ) = γ)
    (hH : s.range ≤ H.toSubgroup) :
    Function.Surjective (firstCoverArithmeticProjection π H) := by
  intro γ
  obtain ⟨g, hg⟩ := QuotientGroup.mk'_surjective
    (arithmeticFirstKernel π.toMonoidHom.ker) (s γ)
  change arithmeticFirstMk π.toMonoidHom.ker g = s γ at hg
  have hmem : g ∈ firstCoverArithmeticSubgroup π.toMonoidHom.ker H := by
    change arithmeticFirstMk π.toMonoidHom.ker g ∈ H
    rw [hg]
    exact hH ⟨γ, rfl⟩
  refine ⟨⟨g, hmem⟩, ?_⟩
  change π g = γ
  calc
    π g = arithmeticFirstProjection π (arithmeticFirstMk π.toMonoidHom.ker g) := rfl
    _ = arithmeticFirstProjection π (s γ) := congrArg (arithmeticFirstProjection π) hg
    _ = γ := hs γ

end ProCGroups.Abelian
