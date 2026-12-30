/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.GaloisCohomology.Dimension.Embedding.KernelAction

/-!
# The defect of a continuous lift

A continuous set-theoretic lift of a homomorphism need not be
multiplicative. Its defect represents a factor set for the pulled-back
conjugation action.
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

include hs he in
/-- The descended kernel action is jointly continuous, as can be
checked using any continuous lift. -/
theorem kernelModule_continuous :
    Continuous (fun t : G × kernelModule α hα φ ↦ (kernelModule α hα φ).ρ t.1 t.2) := by
  have hi : Continuous (includeKernel α hα φ) := continuous_of_discreteTopology
  apply continuous_induced_rng.mpr
  change Continuous (fun t : G × kernelModule α hα φ ↦
    includeKernel α hα φ ((kernelModule α hα φ).ρ t.1 t.2))
  simp only [includeKernel_act α hα φ _ _ (he _)]
  exact ((hs.comp continuous_fst).mul (hi.comp continuous_snd)).mul (hs.comp continuous_fst).inv

/-- The discrepancy between multiplying before lifting and lifting
before multiplying, as an element of the kernel. -/
def defect (g h : G) : kernelModule α hα φ :=
  Additive.ofMul (⟨s g * s h * (s (g * h))⁻¹, by
    change α (s g * s h * (s (g * h))⁻¹) = 1
    rw [map_mul, map_inv, map_mul, he, he, he, map_mul, mul_inv_cancel]⟩ :
      α.toMonoidHom.ker)

omit [IsTopologicalGroup E] in
/-- Evaluation of the defect in E. -/
theorem includeKernel_defect (g h : G) :
    includeKernel α hα φ (defect α hα φ s he g h) = s g * s h * (s (g * h))⁻¹ := rfl

/-- The factor set of an embedding problem relative to a continuous
set-theoretic lift. -/
def factorSetOfLift [IsTopologicalGroup G] : FactorSet (kernelModule α hα φ) where
  value := defect α hα φ s he
  continuous := by
    apply continuous_induced_rng.mpr
    change Continuous (fun t : G × G ↦ s t.1 * s t.2 * (s (t.1 * t.2))⁻¹)
    exact ((hs.comp continuous_fst).mul (hs.comp continuous_snd)).mul
      (hs.comp (continuous_fst.mul continuous_snd)).inv
  cocycle g h k := by
    apply includeKernel_injective α hα φ
    rw [includeKernel_add, includeKernel_add, includeKernel_act α hα φ g _ (he g)]
    simp only [includeKernel_defect, mul_assoc, inv_mul_cancel_left]

end ContinuousCohomology.EmbeddingProblem
