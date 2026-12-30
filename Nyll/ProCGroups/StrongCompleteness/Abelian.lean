/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.StrongCompleteness.AutomaticContinuity
public import Nyll.ProCGroups.FiniteGeneration.Basic
public import Mathlib.GroupTheory.FiniteAbelian.Basic

/-!
# Strong completeness of compact abelian groups

An abstract finite index subgroup contains all powers of the
corresponding exponent. The subgroup of powers is compact, and the
quotient is topologically finitely generated and torsion.
-/

@[expose] public section

namespace ProCGroups

open FiniteGeneration

variable {A : Type*} [CommGroup A] [TopologicalSpace A] [IsTopologicalGroup A] [T2Space A]

/-- A topologically finitely generated Hausdorff torsion abelian
group is finite. -/
theorem finite_of_topologicallyFinitelyGenerated_isMulTorsion
    (hA : TopologicallyFinitelyGenerated A) (ht : IsMulTorsion A) : Finite A := by
  obtain ⟨s, hs⟩ := hA
  let B := Subgroup.closure (s : Set A)
  have : IsMulFG B := Subgroup.isMulFG_iff.mpr ⟨s, rfl⟩
  have : Finite B := CommGroup.finite_of_fg_isMulTorsion B fun b ↦ by
    obtain ⟨n, hn, he⟩ := isOfFinOrder_iff_pow_eq_one.mp (ht b.val)
    exact isOfFinOrder_iff_pow_eq_one.mpr ⟨n, hn, Subtype.ext he⟩
  have hb : B = ⊤ := top_unique (hs.ge.trans
    (B.topologicalClosure_minimal le_rfl (Set.finite_coe_iff.mp ‹Finite B›).isClosed))
  exact Finite.of_surjective B.subtype (fun x ↦ ⟨⟨x, hb.symm ▸ Subgroup.mem_top x⟩, rfl⟩)

variable [CompactSpace A]

/-- The power subgroup of a topologically finitely generated compact
abelian group is open at each positive exponent. -/
theorem isOpen_powerSubgroup (hA : TopologicallyFinitelyGenerated A) {n : ℕ} (hn : n ≠ 0) :
    IsOpen ((powMonoidHom (α := A) n).range : Set A) := by
  let N := (powMonoidHom (α := A) n).range
  have hn' : IsClosed (N : Set A) := (isCompact_range (continuous_id.pow n)).isClosed
  have : T2Space (A ⧸ N) := QuotientGroup.instT2Space (H := N)
  have hg := topologicallyFinitelyGenerated_of_continuousSurjective
    (ContinuousMonoidHom.quotientMk N) (QuotientGroup.mk'_surjective N) hA
  have : Finite (A ⧸ N) := finite_of_topologicallyFinitelyGenerated_isMulTorsion hg fun x ↦ by
    obtain ⟨a, rfl⟩ := QuotientGroup.mk'_surjective N x
    refine isOfFinOrder_iff_pow_eq_one.mpr ⟨n, Nat.pos_of_ne_zero hn, ?_⟩
    rw [← map_pow]
    exact (QuotientGroup.eq_one_iff _).mpr ⟨a, rfl⟩
  have : N.FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
  exact N.isOpen_of_isClosed_of_finiteIndex hn'

/-- **Ribes–Zalesskii, Proposition 4.2.5.** Topologically finitely
generated compact Hausdorff abelian groups are strongly complete. -/
theorem isStronglyComplete_of_commGroup (hA : TopologicallyFinitelyGenerated A) :
    IsStronglyComplete A := by
  intro H _
  apply Subgroup.isOpen_mono _ (isOpen_powerSubgroup hA H.index_ne_zero)
  rintro _ ⟨x, rfl⟩
  exact H.pow_index_mem x

end ProCGroups
