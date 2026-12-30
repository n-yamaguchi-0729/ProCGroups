/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.FreeProC.PerfectKernel.AbelianImages
public import Nyll.ProCGroups.ProC.OpenNormalSubgroups.Separation

/-!
# A finite test for topological perfectness of a normal subgroup
-/

@[expose] public section

namespace ProCGroups.ProC

open FiniteGroupClass

universe u

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G]

/-- A closed normal subgroup of a profinite group is topologically
perfect iff every abelian image of it in a finite quotient of the
ambient group is trivial. -/
theorem closedCommutator_eq_top_iff_abelian_images (K : Subgroup G) [K.Normal]
    (hc : IsClosed (K : Set G)) :
    Subgroup.closedCommutator K = ⊤ ↔
      ∀ U : OpenNormalSubgroup G,
        abelian (K.map (QuotientGroup.mk' (U : Subgroup G))) →
          K.map (QuotientGroup.mk' (U : Subgroup G)) = ⊥ := by
  constructor
  · intro hp U
    exact map_eq_bot_of_perfect_of_abelian K hp
      (ContinuousMonoidHom.quotientMk (U : Subgroup G))
  · intro h
    have : CompactSpace K := hc.isClosedEmbedding_subtypeVal.compactSpace
    let M := (Subgroup.closedCommutator K).map K.subtype
    have : M.Normal := Subgroup.normal_map_subtype_of_topologicallyCharacteristic K
      Subgroup.closedCommutator_topologicallyCharacteristic
    have hm : IsClosed (M : Set G) :=
      ((Subgroup.isClosed_closedCommutator K).isCompact.image continuous_subtypeVal).isClosed
    apply top_unique
    intro x _
    suffices hx : x.val ∈ M by
      obtain ⟨y, hy, he⟩ := hx
      exact K.subtype_injective he ▸ hy
    apply mem_closedSubgroup_of_forall_openNormal_sup (⟨M, hm⟩ : ClosedSubgroup G)
    intro U
    let V := openNormalSubgroup_sup_normal M U
    let q := ContinuousMonoidHom.quotientMk (V : Subgroup G)
    have hle : M ≤ q.toMonoidHom.ker :=
      fun y hy ↦ (QuotientGroup.eq_one_iff y).mpr (show y ∈ (V : Subgroup G) from
        (show M ≤ (V : Subgroup G) from le_sup_left) hy)
    have ha := (closedCommutator_map_subtype_le_ker_iff K q).mp hle
    apply (QuotientGroup.eq_one_iff (N := (V : Subgroup G)) x.val).mp
    have hx : q x.val ∈ K.map (QuotientGroup.mk' (V : Subgroup G)) :=
      ⟨x.val, x.property, rfl⟩
    rw [h V ha] at hx
    exact hx

end ProCGroups.ProC
