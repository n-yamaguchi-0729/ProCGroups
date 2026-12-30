/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.Abelian.SigmaExactSequence
public import Nyll.ProCGroups.Topologies.ContinuousMulEquiv

/-! # The geometric kernel of an arithmetic mixed quotient -/

@[expose] public section

noncomputable section

open ProCGroups

namespace ProCGroups.Abelian.MixedAbelianProSigma

universe u v

variable {P : Type u} [Group P] [TopologicalSpace P] [IsTopologicalGroup P]
  {Γ : Type v} [Group Γ] [TopologicalSpace Γ]
  (sigma : Set ℕ) (π : P →ₜ* Γ) [CompactSpace π.toMonoidHom.ker]

local notation "D" => π.toMonoidHom.ker
local notation "D'" =>
  MonoidHom.ker (ContinuousMonoidHom.toMonoidHom (arithmeticProjection sigma π))

/-- The original geometric group maps into the kernel of the retained
arithmetic projection. -/
def arithmeticGeometricRestriction : D →ₜ* D' where
  toFun x := ⟨arithmeticMk sigma D (x : P), x.property⟩
  map_one' := Subtype.ext (arithmeticMk sigma D).map_one
  map_mul' x y := Subtype.ext ((arithmeticMk sigma D).map_mul (x : P) (y : P))
  continuous_toFun := ((arithmeticMk sigma D).continuous_toFun.comp
    continuous_subtypeVal).subtype_mk _

/-- Exactly the geometric mixed kernel is killed by the arithmetic quotient. -/
theorem arithmeticGeometricRestriction_ker :
    (arithmeticGeometricRestriction sigma π).ker = kernel sigma D := by
  ext x
  change arithmeticGeometricRestriction sigma π x = 1 ↔ x ∈ kernel sigma D
  rw [Subtype.ext_iff]
  change ((x : P) : P ⧸ arithmeticKernel sigma D) = 1 ↔ _
  rw [QuotientGroup.eq_one_iff]
  constructor
  · rintro ⟨y, hy, h⟩
    exact (Subtype.ext h : y = x) ▸ hy
  · intro hx
    exact ⟨x, hx, rfl⟩

/-- The kernel of the marked arithmetic projection is the original geometric
mixed quotient. -/
def arithmeticGeometricKernelEquiv [T2Space P] : Quotient (G := D) sigma ≃ₜ* D' := by
  let f := arithmeticGeometricRestriction sigma π
  let q := QuotientGroup.liftₜ (kernel sigma D) f
    (arithmeticGeometricRestriction_ker sigma π).symm.le
  apply ContinuousMulEquiv.ofBijectiveCompactToT2 q.toMonoidHom q.continuous
  constructor
  · exact (QuotientGroup.injective_lift_iff (kernel sigma D) f.toMonoidHom
      (arithmeticGeometricRestriction_ker sigma π).symm.le).mpr
      (arithmeticGeometricRestriction_ker sigma π).symm
  · rintro ⟨y, hy⟩
    obtain ⟨x, rfl⟩ := QuotientGroup.mk'_surjective (arithmeticKernel sigma D) y
    exact ⟨QuotientGroup.mk' (kernel sigma D) ⟨x, hy⟩, rfl⟩

/-- The comparison sends each original geometric representative to its
arithmetic mixed class. -/
theorem arithmeticGeometricKernelEquiv_apply_mk [T2Space P] (x : D) :
    (arithmeticGeometricKernelEquiv sigma π (mk sigma x) : ArithmeticQuotient sigma D) =
      arithmeticMk sigma D (x : P) := rfl

end ProCGroups.Abelian.MixedAbelianProSigma
