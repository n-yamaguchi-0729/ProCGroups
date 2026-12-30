/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.NormalSubgroups.SimpleRank.Basis

/-!
# Bounding simple ranks by local weight

Distinct simple quotient kernels give distinct clopen subsets. This
bounds the rank by the size of the clopen algebra and, for infinite
profinite groups, by local weight.
-/

@[expose] public section

namespace ProCGroups.NormalSubgroups

open LocalWeight
open scoped Cardinal

variable (S : Type*) [Group S] [TopologicalSpace S] [DiscreteTopology S]
  (G : Type*) [Group G] [TopologicalSpace G]

/-- The number of S-quotient kernels is bounded by the number of clopen subsets. -/
theorem mk_simpleKernels_le_rho : #(simpleKernels S G) ≤ rho G := by
  let f : simpleKernels S G → {U : Set G // IsClopen U} := fun K ↦
    ⟨K.val, by
      have h := ContinuousMonoidHom.isClosed_ker (simpleProjection K)
      rw [ker_simpleProjection] at h
      exact ⟨h, isOpen_of_mem_simpleKernels K.property⟩⟩
  apply Cardinal.mk_le_of_injective (f := f)
  intro A B h
  exact Subtype.ext (SetLike.coe_injective (congrArg Subtype.val h))

variable [CompactSpace G]

/-- The S-rank is bounded by the number of clopen subsets. -/
theorem simpleRank_le_rho : simpleRank S G ≤ rho G :=
  (Cardinal.mk_le_of_injective (Subtype.val_injective (p := fun x ↦ x ∈ simpleBasis S G))).trans
    (mk_simpleKernels_le_rho S G)

variable [T2Space G] [TotallyDisconnectedSpace G] [IsTopologicalGroup G]

/-- In an infinite profinite group, the local weight itself bounds every S-rank. -/
theorem simpleRank_le_localWeight [Infinite G] : simpleRank S G ≤ localWeight G := by
  obtain ⟨h, h'⟩ := localWeight_eq_weight_and_weight_eq_rho_of_infinite_profiniteGroup G
  exact (simpleRank_le_rho S G).trans (h.trans h').ge

/-- **Ribes–Zalesskii, Lemma 8.2.5(a).** Bound the S-rank of a closed
subgroup by the ambient local weight, with a countable bound in the finite case.
The subgroup is given as compact, equivalently closed in G. -/
theorem simpleRank_subgroup_le (K : Subgroup G) [CompactSpace K] :
    simpleRank S K ≤ max (localWeight G) ℵ₀ := by
  have hc : IsClosed (K : Set G) :=
    (isCompact_iff_compactSpace.mpr (inferInstance : CompactSpace K)).isClosed
  refine (simpleRank_le_rho S K).trans ((rho_subtype_le_rho_of_closed G hc).trans ?_)
  cases finite_or_infinite G with
  | inl h =>
    have hρ : rho G < ℵ₀ := Cardinal.mk_lt_aleph0 _
    exact hρ.le.trans (le_max_right _ _)
  | inr h =>
    obtain ⟨he, he'⟩ := localWeight_eq_weight_and_weight_eq_rho_of_infinite_profiniteGroup G
    exact (he.trans he').ge.trans (le_max_left _ _)

end ProCGroups.NormalSubgroups
