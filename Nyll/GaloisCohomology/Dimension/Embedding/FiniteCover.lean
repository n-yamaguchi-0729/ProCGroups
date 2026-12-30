/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.GaloisCohomology.Dimension.Embedding.JointLifting

/-!
# A finite quotient of a profinite group extension

Dividing the covering group by U and the base by its image gives a
commutative square. All compatible pairs come from the covering group.
-/

@[expose] public section

noncomputable section

namespace ContinuousCohomology.EmbeddingProblem

open ProCGroups ProCGroups.ProC ProCGroups.ProC.OpenNormalSubgroup

universe u v w

variable {E : Type u} [Group E] [TopologicalSpace E]
  {B : Type v} [Group B] [TopologicalSpace B]
  [IsTopologicalGroup E] [CompactSpace E] [T2Space B]
  (α : E →ₜ* B) (hα : Function.Surjective α) (U : OpenNormalSubgroup E)

/-- The open normal subgroup of the base induced by an open normal
subgroup of the covering group. -/
def baseImage : OpenNormalSubgroup B :=
  OpenNormalSubgroup.map α (ContinuousMonoidHom.isOpenMap_of_surjective_compact_t2 α hα) hα U

/-- The epimorphism between the two finite quotients. -/
def finiteCover : (E ⧸ (U : Subgroup E)) →ₜ* (B ⧸ (baseImage α hα U : Subgroup B)) :=
  QuotientGroup.liftₜ (U : Subgroup E) ((quotientProj (baseImage α hα U)).comp α)
    (fun x hx ↦ (QuotientGroup.eq_one_iff (N := (baseImage α hα U : Subgroup B))
      (α x)).mpr ⟨x, hx, rfl⟩)

/-- Commutativity of the quotient square. -/
theorem finiteCover_apply (x : E) :
    finiteCover α hα U (quotientProj U x) = quotientProj (baseImage α hα U) (α x) := rfl

/-- The induced finite homomorphism remains onto. -/
theorem finiteCover_surjective : Function.Surjective (finiteCover α hα U) := by
  intro y
  obtain ⟨b, rfl⟩ := quotientProj_surjective (baseImage α hα U) y
  obtain ⟨x, rfl⟩ := hα b
  exact ⟨quotientProj U x, rfl⟩

/-- Compatible elements of the base and the covering quotient are
realized by a single element of the covering group. -/
theorem exists_joint_preimage (b : B) (d : E ⧸ (U : Subgroup E))
    (he : finiteCover α hα U d = quotientProj (baseImage α hα U) b) :
    ∃ x : E, α x = b ∧ quotientProj U x = d := by
  obtain ⟨x, rfl⟩ := quotientProj_surjective U d
  have hm : (α x)⁻¹ * b ∈ (U : Subgroup E).map α.toMonoidHom :=
    (QuotientGroup.eq (s := (baseImage α hα U : Subgroup B))).mp he
  obtain ⟨u, hu, hu'⟩ := hm
  change α u = (α x)⁻¹ * b at hu'
  refine ⟨x * u, ?_, ?_⟩
  · rw [map_mul, hu', mul_inv_cancel_left]
  have hq : quotientProj U u = 1 := (QuotientGroup.eq_one_iff u).mpr hu
  rw [map_mul, hq, mul_one]

/-- If U misses the kernel, the original cover is recovered by
pullback from its finite quotient. -/
theorem exists_lift_of_finiteCover_lift (hu : Disjoint (U : Subgroup E) α.toMonoidHom.ker)
    {G : Type*} [Group G] [TopologicalSpace G] (φ : G →ₜ* B)
    (ψ : G →ₜ* (E ⧸ (U : Subgroup E)))
    (hψ : (finiteCover α hα U).comp ψ = (quotientProj (baseImage α hα U)).comp φ) :
    ∃ f : G →ₜ* E, α.comp f = φ ∧ (quotientProj U).comp f = ψ := by
  have hq : (quotientProj U).toMonoidHom.ker = (U : Subgroup E) := ker_quotientProj U
  exact exists_joint_lift α (quotientProj U) (hq.symm ▸ hu) φ ψ fun g ↦
    exists_joint_preimage α hα U (φ g) (ψ g) (DFunLike.congr_fun hψ g)

end ContinuousCohomology.EmbeddingProblem
