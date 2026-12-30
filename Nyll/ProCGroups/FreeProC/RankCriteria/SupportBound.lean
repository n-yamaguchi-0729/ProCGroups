/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.FreeProC.RankCriteria.GeneratorBounds
public import Nyll.ProCGroups.FreeProC.Lifting.KernelSeries

/-!
# Support of a family converging to one

A family converging to one in a profinite group of smaller local
weight has a full-sized fiber at the identity.
-/

@[expose] public section

namespace ProCGroups.FreeProC.FamilyConvergesToOneAlongOpenSubgroups

open LocalWeight ProC
open scoped Cardinal

universe u

variable {X : Type u}
    {B : Type u} [Group B] [TopologicalSpace B] [IsTopologicalGroup B]
    [CompactSpace B] [T2Space B] [TotallyDisconnectedSpace B]
    {f : X → B} (hf : FamilyConvergesToOneAlongOpenSubgroups f)

include hf

omit [IsTopologicalGroup B] [CompactSpace B] [T2Space B] [TotallyDisconnectedSpace B] in
/-- A convergent family in a discrete group has finite support. -/
theorem finite_support [DiscreteTopology B] : {x | f x ≠ 1}.Finite := by
  let U : OpenSubgroup B := ⟨⊥, isOpen_discrete _⟩
  exact hf U

/-- For infinite profinite targets, the local weight bounds the size
of the support of any converging family. -/
theorem mk_support_le [Infinite B] : #{x | f x ≠ 1} ≤ localWeight B := by
  obtain ⟨ι, U, _, hu, hw⟩ := exists_separating_openNormal (⊤ : Subgroup B)
    (⊥ : Subgroup B) isClosed_singleton
  rw [quotientLocalWeight_top isClosed_singleton] at hw
  have hi := hw.trans (quotientLocalWeight_le _)
  have ha := aleph0_le_localWeight_of_infinite_profiniteGroup B
  let S (i : ι) := {x | f x ∉ (U i : Set B)}
  have hs : {x | f x ≠ 1} ⊆ ⋃ i, S i := by
    intro x hx
    by_contra h
    apply hx
    apply hu _ (Subgroup.mem_top _)
    intro i
    by_contra hxi
    exact h (Set.mem_iUnion.mpr ⟨i, hxi⟩)
  refine (Cardinal.mk_le_mk_of_subset hs).trans ((Cardinal.mk_iUnion_le S).trans ?_)
  have hb : (⨆ i, #(S i)) ≤ localWeight B := by
    apply ciSup_le'
    intro i
    exact (Cardinal.mk_lt_aleph0_iff.mpr (hf (U i).toOpenSubgroup).to_subtype).le.trans ha
  exact (mul_le_mul' hi hb).trans (Cardinal.mul_eq_self ha).le

/-- A small target can see strictly fewer than all the indices of
an infinite converging family. -/
theorem mk_support_lt [Infinite X] (hw : localWeight B < #X) : #{x | f x ≠ 1} < #X := by
  rcases finite_or_infinite B with h | h
  · have : DiscreteTopology B := Finite.instDiscreteTopology
    exact (Cardinal.mk_lt_aleph0_iff.mpr hf.finite_support.to_subtype).trans_le
      (Cardinal.aleph0_le_mk X)
  · exact hf.mk_support_le.trans_lt hw

/-- The indices sent to the identity have the full cardinality of the
source whenever the target has smaller local weight. -/
theorem mk_one_fiber [Infinite X] (hw : localWeight B < #X) :
    #{x | f x = 1} = #X := by
  have he : {x | f x = 1} = {x | f x ≠ 1}ᶜ := by
    ext x
    exact not_not.symm
  rw [he]
  exact Cardinal.mk_compl_of_infinite _ (hf.mk_support_lt hw)

end ProCGroups.FreeProC.FamilyConvergesToOneAlongOpenSubgroups
