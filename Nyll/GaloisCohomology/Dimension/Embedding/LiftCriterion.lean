/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.GaloisCohomology.Dimension.Embedding.LiftDefect
public import Nyll.GaloisCohomology.Dimension.Embedding.SplittingObstruction

/-!
# Obstructions to weak solutions of embedding problems

Correcting any continuous lift by a kernel-valued function gives a
homomorphism precisely when that function solves the splitting equation.
Thus the actual class in continuous second cohomology detects weak
solvability.
-/

@[expose] public section

noncomputable section

open TopRep ContRepresentation ProCGroups.FiniteStepSolvableQuotients
open scoped IsMulCommutative

namespace ContinuousCohomology.EmbeddingProblem

universe u v

variable {G E : Type u} {B : Type v} [Group G] [Group E] [Group B]
  [TopologicalSpace G] [TopologicalSpace E] [TopologicalSpace B]
  (α : E →ₜ* B) (hα : Function.Surjective α) (φ : G →ₜ* B)
  [IsMulCommutative α.toMonoidHom.ker]
  [Finite α.toMonoidHom.ker] [T2Space E] [IsTopologicalGroup E]

variable (s : G → E) (hs : Continuous s) (he : ∀ g : G, α (s g) = φ g)

variable [IsTopologicalGroup G]

omit [IsTopologicalGroup E] [IsTopologicalGroup G] in
private theorem correction_mul (b : G → kernelModule α hα φ)
    (hb : ∀ g h : G, b (g * h) = b g + (kernelModule α hα φ).ρ g (b h) +
      defect α hα φ s he g h) (g h : G) :
    includeKernel α hα φ (b (g * h)) * s (g * h) =
      includeKernel α hα φ (b g) * s g * (includeKernel α hα φ (b h) * s h) := by
  rw [hb, includeKernel_add, includeKernel_add, includeKernel_act α hα φ g _ (he g)]
  simp only [includeKernel_defect, mul_assoc, inv_mul_cancel, mul_one, inv_mul_cancel_left]

/-- If the defect splits, correction of the continuous lift gives a
continuous homomorphism lifting the prescribed map. -/
theorem exists_lift_of_splits (h : (factorSetOfLift α hα φ s hs he).Splits) :
    ∃ ψ : G →ₜ* E, α.comp ψ = φ := by
  obtain ⟨b, hb⟩ := h
  have hi : Continuous (includeKernel α hα φ) := continuous_of_discreteTopology
  let ψ : G →ₜ* E :=
    ⟨MonoidHom.mk' (fun g ↦ includeKernel α hα φ (b g) * s g)
      (correction_mul α hα φ s he b hb), (hi.comp b.continuous).mul hs⟩
  refine ⟨ψ, ContinuousMonoidHom.ext fun g ↦ ?_⟩
  have hk : α (includeKernel α hα φ (b g)) = 1 :=
    (show Additive α.toMonoidHom.ker from b g).toMul.property
  change α (includeKernel α hα φ (b g) * s g) = φ g
  rw [map_mul, hk, one_mul, he]

/-- A homomorphic lift gives a splitting function by comparing with
the continuous lift used to define the defect. -/
theorem splits_of_lift (ψ : G →ₜ* E) (hψ : α.comp ψ = φ) :
    (factorSetOfLift α hα φ s hs he).Splits := by
  have h (g : G) : ψ g * (s g)⁻¹ ∈ α.toMonoidHom.ker := by
    change α (ψ g * (s g)⁻¹) = 1
    rw [map_mul, map_inv, he, show α (ψ g) = φ g from DFunLike.congr_fun hψ g, mul_inv_cancel]
  let b : C(G, kernelModule α hα φ) :=
    ⟨fun g ↦ Additive.ofMul (⟨_, h g⟩ : α.toMonoidHom.ker),
      (ψ.continuous.mul hs.inv).subtype_mk h⟩
  have hb (g : G) : includeKernel α hα φ (b g) = ψ g * (s g)⁻¹ := rfl
  refine ⟨b, fun g k ↦ ?_⟩
  apply includeKernel_injective α hα φ
  rw [includeKernel_add, includeKernel_add, includeKernel_act α hα φ g _ (he g)]
  dsimp only [factorSetOfLift]
  simp only [includeKernel_defect, hb, map_mul, mul_assoc, inv_mul_cancel_left]

/-- The weak lifting problem has a solution exactly when its obstruction
in H² of the pulled-back kernel module vanishes. -/
theorem class_eq_zero_iff_exists_lift :
    (factorSetOfLift α hα φ s hs he).cohomologyClass
        (kernelModule_continuous α hα φ s hs he) = 0 ↔
      ∃ ψ : G →ₜ* E, α.comp ψ = φ := by
  rw [FactorSet.class_eq_zero_iff_splits]
  exact ⟨exists_lift_of_splits α hα φ s hs he,
    fun ⟨ψ, hψ⟩ ↦ splits_of_lift α hα φ s hs he ψ hψ⟩

end ContinuousCohomology.EmbeddingProblem
