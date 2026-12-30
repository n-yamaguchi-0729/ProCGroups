/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.FreeProC.ResidualQuotients.Epimorphisms
public import Nyll.ProCGroups.Topologies.Conjugation
public import Nyll.ProCGroups.Topologies.TopologicallyCharacteristicSubgroups

/-!
# Characteristicity of the residual core
-/

@[expose] public section

namespace ProCGroups

universe u

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

/-- A topologically characteristic subgroup of a normal subgroup is
normal in the ambient group. -/
theorem Subgroup.normal_map_subtype_of_topologicallyCharacteristic
    (K : Subgroup G) [K.Normal] {N : Subgroup K} (hN : N.TopologicallyCharacteristic) :
    (N.map K.subtype).Normal := by
  constructor
  rintro _ ⟨y, hy, rfl⟩ g
  let e := Subgroup.conjNormalContinuousMulEquiv K g
  have he : e y ∈ N := by
    rw [← Subgroup.topologicallyCharacteristic_iff_map_eq.mp hN e]
    exact ⟨y, hy, rfl⟩
  exact ⟨e y, he, MulAut.conjNormal_apply g y⟩

namespace ProC

variable {C : FiniteGroupClass.{u}} (hC : C.Formation)
    [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G]

include hC in
/-- The residual core of a profinite group is topologically characteristic
for every formation. -/
theorem proCResidualCore_topologicallyCharacteristic :
    (proCResidualCore C G).TopologicallyCharacteristic := by
  apply Subgroup.topologicallyCharacteristic_iff_map_eq.mpr
  intro e
  exact map_proCResidualCore_eq_of_epimorphism hC
    (⟨e.toMulEquiv.toMonoidHom, e.continuous⟩ : G →ₜ* G) e.surjective

include hC in
/-- The residual core of a closed normal subgroup is normal in the
ambient group. -/
theorem proCResidualCore_map_subtype_normal (K : Subgroup G) [K.Normal]
    (hc : IsClosed (K : Set G)) : ((proCResidualCore C K).map K.subtype).Normal := by
  have : CompactSpace K := hc.isClosedEmbedding_subtypeVal.compactSpace
  exact Subgroup.normal_map_subtype_of_topologicallyCharacteristic K
    (proCResidualCore_topologicallyCharacteristic hC)

end ProC

end ProCGroups
