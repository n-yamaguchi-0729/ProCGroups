/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.ProP.ProPFrattiniDetection

/-!
# Normal open overgroups suffice for Frattini detection

For a normal subgroup, the normal core of every open overgroup still contains that subgroup.
Functoriality of the closed power--commutator subgroup therefore reduces the detection
theorem to normal open overgroups. This lets Galois-cover ranks suffice in the curve
application.
-/

@[expose] public section

namespace ClassFieldTower.ProP

open ProCGroups ProCGroups.ProC

universe u

/-- A normal subgroup is trivial if it lies in every normal open overgroup's Frattini subgroup. -/
theorem normalSubgroup_eq_bot_of_le_openNormal_frattini
    {p : ℕ} [Fact p.Prime]
    {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G]
    (hG : HasPGroupOpenNormalBasis p G) (R : Subgroup G) [R.Normal]
    (hmin : ∀ U : OpenNormalSubgroup G, R ≤ (U : Subgroup G) →
      R ≤ (closedPowerCommutator p (U : Subgroup G)).map (U : Subgroup G).subtype) :
    R = ⊥ := by
  apply subgroup_eq_bot_of_le_open_frattini hG R
  intro U hRU
  let N := ProCGroups.ProC.OpenNormalSubgroup.normalCore U
  have hRN : R ≤ (N : Subgroup G) := Subgroup.normal_le_normalCore.mpr hRU
  have hNU : (N : Subgroup G) ≤ U.toSubgroup :=
    ProCGroups.ProC.OpenNormalSubgroup.normalCore_le U
  let f : (N : Subgroup G) →ₜ* U.toSubgroup :=
    { toMonoidHom := Subgroup.inclusion hNU
      continuous_toFun := continuous_subtypeVal.subtype_mk _ }
  intro x hx
  obtain ⟨y, hy, hyx⟩ := hmin N hRN hx
  refine ⟨f y, ?_, hyx⟩
  exact closedPowerCommutator_map_le p (N : Subgroup G) f ⟨y, hy, rfl⟩

end ClassFieldTower.ProP
