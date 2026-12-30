/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.Abelian.FirstQuotientRamification

/-! # Procyclic normal generators under continuous surjections -/

public section

namespace ProCGroups.Abelian

/-- A continuous surjection transports a procyclic normal generator of the
closed commutator subgroup and identifies the image of the procyclic subgroup. -/
theorem closedCommutator_eq_normalClosure_of_procyclic_cusp
    {G H : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
    [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [T2Space H]
    (f : G →ₜ* H) (hf : Function.Surjective f) (I : Subgroup G) (z : G)
    (hD : Subgroup.closedCommutator G = (Subgroup.normalClosure (I : Set G)).topologicalClosure)
    (hI : I = (Subgroup.zpowers z).topologicalClosure) :
    Subgroup.closedCommutator H = (Subgroup.normalClosure ({f z} : Set H)).topologicalClosure ∧
      I.map f.toMonoidHom = (Subgroup.zpowers (f z)).topologicalClosure := by
  have hzI : z ∈ I := hI.symm ▸ (Subgroup.zpowers z).le_topologicalClosure
    (Subgroup.mem_zpowers z)
  have hsource : Subgroup.closedCommutator G =
      (Subgroup.normalClosure ({z} : Set G)).topologicalClosure := by
    rw [hD]
    let N := (Subgroup.normalClosure ({z} : Set G)).topologicalClosure
    let : N.Normal := Subgroup.is_normal_topologicalClosure _
    have hN : IsClosed (N : Set G) := Subgroup.isClosed_topologicalClosure _
    apply le_antisymm
    · apply Subgroup.topologicalClosure_minimal _ _ hN
      apply Subgroup.normalClosure_le_normal
      change I ≤ N
      rw [hI]
      exact Subgroup.topologicalClosure_minimal _ (Subgroup.zpowers_le.mpr
        (Subgroup.le_topologicalClosure _ (Subgroup.subset_normalClosure (Set.mem_singleton z)))) hN
    · exact Subgroup.topologicalClosure_mono (Subgroup.normalClosure_mono fun r hr =>
        (Set.mem_singleton_iff.mp hr).symm ▸ hzI)
  have htop : (⊤ : Subgroup G).map f.toMonoidHom = ⊤ := by
    rw [Subgroup.map_top, MonoidHom.range_eq_top]
    exact hf
  have hcomm : (Subgroup.closedCommutator G).map f.toMonoidHom =
      Subgroup.closedCommutator H :=
    FiniteStepSolvableQuotients.map_closedCommutator_eq_of_map_eq (f := f) htop htop
      (f.continuous.isClosedMap _ (Subgroup.isClosed_closedCommutator G))
  constructor
  · rw [← hcomm, hsource, map_closedNormalClosure_of_surjective f hf, Set.image_singleton]
  · rw [hI]
    have hpower : (Subgroup.zpowers z).map f.toMonoidHom = Subgroup.zpowers (f z) :=
      MonoidHom.map_zpowers f.toMonoidHom z
    rw [← hpower]
    apply SetLike.coe_injective
    change f '' closure (Subgroup.zpowers z : Set G) = closure (f '' (Subgroup.zpowers z : Set G))
    exact (f.continuous.isClosedMap.closure_image_eq_of_continuous f.continuous _).symm

end ProCGroups.Abelian
