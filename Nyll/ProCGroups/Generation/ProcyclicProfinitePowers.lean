/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.Completion.ProfiniteIntegerUnitPivot
public import Nyll.ProCGroups.FreeProC.ProfiniteBasisPowers

/-! # Comparing generators of a closed procyclic subgroup -/

public section

namespace ProCGroups.Completion

open ProCGroups.ProC

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G]

/-- Profinite powers of an element fill the closure of its integer powers. -/
theorem profinitePowerHom_range_eq_closure_zpowers (g : G) :
    (profinitePowerHom g).toMonoidHom.range = (Subgroup.zpowers g).topologicalClosure := by
  apply le_antisymm
  · rintro _ ⟨a, rfl⟩
    change profinitePowerHom g (Multiplicative.ofAdd a.toAdd) ∈
      (Subgroup.zpowers g).topologicalClosure
    refine denseRange_intToProCInteger_allFinite.induction_on a.toAdd ?_ ?_
    · exact (Subgroup.zpowers g).isClosed_topologicalClosure.preimage
        ((profinitePowerHom g).continuous_toFun.comp continuous_ofAdd)
    · intro n
      change profinitePowerHom g (Multiplicative.ofAdd (n : ProfiniteInteger)) ∈
        (Subgroup.zpowers g).topologicalClosure
      rw [profinitePowerHom_int]
      exact (Subgroup.zpowers g).le_topologicalClosure (Subgroup.zpow_mem_zpowers g n)
  · apply (Subgroup.zpowers g).topologicalClosure_minimal
    · exact Subgroup.zpowers_le.mpr
        ⟨Multiplicative.ofAdd (1 : ProfiniteInteger), profinitePowerHom_one g⟩
    · exact (profinitePowerHom g).continuous_toFun.isClosedMap.isClosed_range

/-- Two topological generators of the same closed procyclic subgroup differ
by a unit profinite power, also when the subgroup has missing prime factors. -/
theorem exists_profiniteUnitPower_eq_of_zpowersClosure_eq (g h : G)
    (hgh : (Subgroup.zpowers g).topologicalClosure = (Subgroup.zpowers h).topologicalClosure) :
    ∃ u : ProfiniteIntegerˣ,
      profinitePowerHom g (Multiplicative.ofAdd (u : ProfiniteInteger)) = h := by
  have ha : h ∈ (profinitePowerHom g).toMonoidHom.range := by
    rw [profinitePowerHom_range_eq_closure_zpowers, hgh]
    exact (Subgroup.zpowers h).le_topologicalClosure (Subgroup.mem_zpowers h)
  have hb : g ∈ (profinitePowerHom h).toMonoidHom.range := by
    rw [profinitePowerHom_range_eq_closure_zpowers, ← hgh]
    exact (Subgroup.zpowers g).le_topologicalClosure (Subgroup.mem_zpowers g)
  obtain ⟨a, ha⟩ := ha
  obtain ⟨b, hb⟩ := hb
  change profinitePowerHom g (Multiplicative.ofAdd a.toAdd) = h at ha
  change profinitePowerHom h (Multiplicative.ofAdd b.toAdd) = g at hb
  have hab : profinitePowerHom g (Multiplicative.ofAdd (a.toAdd * b.toAdd)) = g := by
    rw [← profinitePowerHom_mul, ha, hb]
  let k : ProfiniteInteger := 1 - a.toAdd * b.toAdd
  have hk : profinitePowerHom g (Multiplicative.ofAdd k) = 1 := by
    change profinitePowerHom g
      (Multiplicative.ofAdd (1 : ProfiniteInteger) /
        Multiplicative.ofAdd (a.toAdd * b.toAdd)) = 1
    rw [map_div, profinitePowerHom_one, hab, div_self']
  obtain ⟨t, ht⟩ := profiniteInteger_exists_unit_pivot a.toAdd k b.toAdd 1 (by
    change a.toAdd * b.toAdd + (1 - a.toAdd * b.toAdd) * 1 = 1
    ring)
  obtain ⟨u, hu⟩ := ht
  refine ⟨u, ?_⟩
  rw [hu]
  change profinitePowerHom g (Multiplicative.ofAdd a.toAdd *
    Multiplicative.ofAdd (t * k)) = h
  rw [map_mul, ha, mul_comm t k, ← profinitePowerHom_mul, hk]
  let one : G →ₜ* G := ⟨1, continuous_const⟩
  have hOne : profinitePowerHom (1 : G) (Multiplicative.ofAdd t) = 1 :=
    (map_profinitePowerHom one g t).symm
  rw [hOne, mul_one]

end ProCGroups.Completion
