/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.Algebra.Exact.Basic
public import Nyll.ProCGroups.Completion.QuotientMap
public import Nyll.ProCGroups.ProC.Quotients.ClosedNormal

/-!
# Right exactness of pro-C completion

For a surjection the completed kernel is the closure of the original
kernel inside the completion. This statement does not require closure
of the formation under normal subgroups.
-/

@[expose] public section

namespace ProCGroups.Completion

open FiniteGroupClass ProC

universe u

variable {C : FiniteGroupClass.{u}} (hC : C.Formation) {G H : Type u} [Group G] [Group H]

variable {f : G →* H}

/-- The kernel of a completed surjection is the closure of the
canonical image of the original kernel. -/
theorem ker_completionMap_of_surjective (hs : Function.Surjective f) :
    (completionMap hC f (continuous_of_surjective hC hs)).toMonoidHom.ker =
      (f.ker.map (canonicalHom hC G)).topologicalClosure := by
  let N := (f.ker.map (canonicalHom hC G)).topologicalClosure
  have : N.Normal := normal_closure_map _ (denseRange_canonicalHom hC G) _
  have hc : IsClosed (N : Set (proCCompletion C hC G)) := Subgroup.isClosed_topologicalClosure _
  have := totallyDisconnectedSpace_quotient_closedNormal N hc
  let q := ContinuousMonoidHom.quotientMk N
  have hq := HasOpenNormalBasisInClass.of_surjective hC (proCCompletion C hC G).property q
    (QuotientGroup.mk'_surjective N)
  apply le_antisymm
  · obtain ⟨F, hF, _⟩ := existsUnique_descend_completionMap hC hs hq q fun x hx ↦
      (QuotientGroup.eq_one_iff _).mpr
        ((f.ker.map (canonicalHom hC G)).le_topologicalClosure ⟨x, hx, rfl⟩)
    intro x hx
    apply (QuotientGroup.eq_one_iff _).mp
    change q x = 1
    rw [← hF]
    exact (congrArg F (MonoidHom.mem_ker.mp hx)).trans (map_one F)
  · apply Subgroup.topologicalClosure_minimal _ _ (ContinuousMonoidHom.isClosed_ker _)
    rintro _ ⟨x, hx, rfl⟩
    change completionMap hC f _ (canonicalHom hC G x) = 1
    rw [completionMap_apply, MonoidHom.mem_ker.mp hx, map_one]

variable {K : Type u} [Group K] {i : K →* G} (hN : C.NormalSubgroupClosed)
    (he : Function.MulExact i f)

include hN he in
/-- In an exact pair the first arrow is continuous in the full
pro-\(C\) topologies for a normal-subgroup-closed formation. -/
theorem continuous_of_mulExact :
    @Continuous K G (proCTopology hC K) (proCTopology hC G) i := by
  apply continuous_of_normal_range hC hN
  rw [← MonoidHom.mulExact_iff.mp he]
  infer_instance

/-- **Ribes–Zalesskii, Proposition 3.2.5.** Pro-\(C\) completion is
right exact when the formation is closed under normal subgroups.
Injectivity of the first map is unnecessary. -/
theorem rightExact_completion (hs : Function.Surjective f) :
    Function.MulExact (completionMap hC i (continuous_of_mulExact hC hN he))
      (completionMap hC f (continuous_of_surjective hC hs)) ∧
      Function.Surjective (completionMap hC f (continuous_of_surjective hC hs)) := by
  refine ⟨?_, surjective_completionMap hC hs⟩
  apply (MonoidHom.mulExact_iff
    (f := (completionMap hC i (continuous_of_mulExact hC hN he)).toMonoidHom)
    (g := (completionMap hC f (continuous_of_surjective hC hs)).toMonoidHom)).mpr
  rw [ker_completionMap_of_surjective hC hs, range_completionMap, MonoidHom.mulExact_iff.mp he]

end ProCGroups.Completion
