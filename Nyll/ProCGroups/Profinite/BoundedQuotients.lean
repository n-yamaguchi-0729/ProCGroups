/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Topology.Algebra.OpenSubgroup
public import Mathlib.GroupTheory.Index
public import Mathlib.Topology.Algebra.ContinuousMonoidHom

/-! # A common open kernel for representations of bounded order -/

public section

universe u v

namespace ProCGroups

/-- If only finitely many open normal subgroups have index at most `n`,
the kernels of all continuous maps to discrete groups of order at most
`n` contain one and the same open normal subgroup. -/
theorem exists_openNormal_le_ker_of_finite_bounded_quotients
    {G : Type u} [Group G] [TopologicalSpace G] (n : ℕ)
    (h : Set.Finite {U : OpenNormalSubgroup G | U.toSubgroup.index ≤ n}) :
    ∃ U : OpenNormalSubgroup G, ∀ (A : Type v) [Group A] [Finite A]
      [TopologicalSpace A] [DiscreteTopology A], Nat.card A ≤ n →
        ∀ χ : G →ₜ* A, U.toSubgroup ≤ χ.toMonoidHom.ker := by
  let I := {U : OpenNormalSubgroup G | U.toSubgroup.index ≤ n}
  have : Finite I := h
  let H := ⨅ i : I, i.val.toSubgroup
  have ho : IsOpen (H : Set G) := by
    have he : (H : Set G) = ⋂ i : I, (i.val : Set G) := by
      ext x
      simp only [H, SetLike.mem_coe, Subgroup.mem_iInf, Set.mem_iInter]
      rfl
    rw [he]
    exact isOpen_iInter_of_finite fun i ↦ i.val.isOpen
  have hn : H.Normal := Subgroup.normal_iInf_normal (fun i ↦ i.val.isNormal')
  refine ⟨⟨⟨H, ho⟩, hn⟩, ?_⟩
  intro A _ _ _ _ hA χ
  have hopen : IsOpen (χ.toMonoidHom.ker : Set G) :=
    (isOpen_discrete ({1} : Set A)).preimage χ.continuous
  let N : OpenNormalSubgroup G := ⟨⟨χ.toMonoidHom.ker, hopen⟩, inferInstance⟩
  have hi : N ∈ I := by
    change χ.toMonoidHom.ker.index ≤ n
    rw [Subgroup.index_ker]
    exact (Nat.card_le_card_of_injective _ χ.toMonoidHom.range.subtype_injective).trans hA
  exact iInf_le (fun i : I ↦ i.val.toSubgroup) ⟨N, hi⟩

end ProCGroups
