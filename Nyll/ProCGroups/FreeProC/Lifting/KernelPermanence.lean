/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.Topology.Algebra.IsUniformGroup.DiscreteSubgroup
public import Nyll.ProCGroups.ProC.Subgroups.Closed
public import Nyll.ProCGroups.Topologies.ContinuousMonoidHom

/-!
# Pro-class kernels and factorizations
-/

@[expose] public section

namespace ProCGroups.ProC.HasOpenNormalBasisInClass

universe u

variable {A : Type u} [Group A] [TopologicalSpace A] [IsTopologicalGroup A]
    {D : FiniteGroupClass.{u}}

/-- A closed subgroup contained in a pro-`D` subgroup is pro-`D`,
with both subgroups carrying their ambient topologies. -/
theorem of_le_isClosed (hD : D.SubgroupClosed) {M N : Subgroup A}
    (hN : HasOpenNormalBasisInClass D N) (hle : M ≤ N) (hm : IsClosed (M : Set A)) :
    HasOpenNormalBasisInClass D M := by
  have hc : IsClosed (M.subgroupOf N : Set N) := hm.preimage continuous_subtypeVal
  exact (of_isClosed_subgroup D.isomClosed hD hN (M.subgroupOf N) hc).ofContinuousMulEquiv
    (Subgroup.subgroupOfContinuousMulEquivOfLe hle)

variable [CompactSpace A] [T2Space A] [TotallyDisconnectedSpace A]
    {B : Type u} [Group B] [TopologicalSpace B] [T2Space B]
    {H : Type u} [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [T2Space H]

/-- In a factorization of an epimorphism through a quotient, the kernel
of the second factor is a continuous quotient of the original kernel. -/
theorem ker_of_factor (hD : D.Formation)
    {α : A →ₜ* B} (hk : HasOpenNormalBasisInClass D α.toMonoidHom.ker)
    (q : A →ₜ* H) (hq : Function.Surjective q) (β : H →ₜ* B) (he : β.comp q = α) :
    HasOpenNormalBasisInClass D β.toMonoidHom.ker := by
  have : CompactSpace α.toMonoidHom.ker :=
    (ContinuousMonoidHom.isClosed_ker α).isClosedEmbedding_subtypeVal.compactSpace
  have hm (a : α.toMonoidHom.ker) : q a.val ∈ β.toMonoidHom.ker := by
    change β.comp q a.val = 1
    rw [he]
    exact a.property
  let f : α.toMonoidHom.ker →ₜ* β.toMonoidHom.ker :=
    ⟨(q.toMonoidHom.comp α.toMonoidHom.ker.subtype).codRestrict β.toMonoidHom.ker hm,
      (q.continuous.comp continuous_subtypeVal).subtype_mk hm⟩
  apply of_surjective hD hk f
  rintro ⟨x, hx⟩
  obtain ⟨a, rfl⟩ := hq x
  have ha : a ∈ α.toMonoidHom.ker := by
    rw [← he]
    exact hx
  exact ⟨⟨a, ha⟩, rfl⟩

end ProCGroups.ProC.HasOpenNormalBasisInClass
