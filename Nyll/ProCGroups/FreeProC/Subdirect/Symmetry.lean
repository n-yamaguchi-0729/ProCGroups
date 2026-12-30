/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.FreeProC.Subdirect.Kernels

/-!
# Symmetry of closed subdirect products
-/

@[expose] public section

namespace ProCGroups.FreeProC.Characterization

universe u

variable {G H : Type u} [Group G] [Group H] [TopologicalSpace G] [TopologicalSpace H]
    {R T : Subgroup (G × H)}

section

omit [TopologicalSpace G] [TopologicalSpace H]

/-- The same subgroup regarded as a relation in the opposite direction. -/
def swapRelation (R : Subgroup (G × H)) : Subgroup (H × G) :=
  R.comap MulEquiv.prodComm.toMonoidHom

/-- Swapping the factors preserves refinement. -/
theorem swapRelation_mono (h : T ≤ R) : swapRelation T ≤ swapRelation R := fun _ hx ↦ h hx

/-- Reversing a relation twice returns the original relation. -/
@[simp]
theorem swapRelation_swapRelation (R : Subgroup (G × H)) :
    swapRelation (swapRelation R) = R := by
  ext
  rfl

/-- Reversal interchanges the kernels. -/
@[simp]
theorem goursatFst_swapRelation (R : Subgroup (G × H)) :
    (swapRelation R).goursatFst = R.goursatSnd := by
  ext
  rw [Subgroup.mem_goursatFst, Subgroup.mem_goursatSnd]
  rfl

/-- The second kernel after reversal is the original first kernel. -/
@[simp]
theorem goursatSnd_swapRelation (R : Subgroup (G × H)) :
    (swapRelation R).goursatSnd = R.goursatFst := by
  ext
  rw [Subgroup.mem_goursatFst, Subgroup.mem_goursatSnd]
  rfl

end

/-- Reversal preserves closedness and surjectivity of both projections. -/
theorem IsClosedSubdirect.swap (hR : IsClosedSubdirect R) :
    IsClosedSubdirect (swapRelation R) :=
  ⟨hR.closed.preimage continuous_swap, hR.right, hR.left⟩

end ProCGroups.FreeProC.Characterization
