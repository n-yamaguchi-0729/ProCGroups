/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.ProP.ProfiniteFrattini

/-!
# Detecting a subgroup through open Frattini subgroups

A subgroup of a pro-p group that lies in the Frattini subgroup of every open overgroup is
trivial. In each finite quotient, take the inverse image of the given subgroup's image. Its
image would equal its own Frattini subgroup, so finite Burnside--Frattini forces that image
to be trivial. Neither closedness nor normality of the given subgroup is needed.
-/

@[expose] public section

namespace ClassFieldTower.ProP

open ProCGroups ProCGroups.ProC

universe u

/-- A subgroup contained in every open overgroup's Frattini subgroup is trivial. -/
theorem subgroup_eq_bot_of_le_open_frattini
    {p : ℕ} [Fact p.Prime]
    {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G]
    (hG : HasPGroupOpenNormalBasis p G) (R : Subgroup G)
    (hmin : ∀ U : OpenSubgroup G, R ≤ U.toSubgroup →
      R ≤ (closedPowerCommutator p U.toSubgroup).map U.toSubgroup.subtype) :
    R = ⊥ := by
  apply bot_unique
  intro x hx
  apply Subgroup.mem_bot.mpr
  apply ProCGroups.ProC.OpenNormalSubgroup.eq_of_forall_quotientProj_eq
  intro N
  let π := ProCGroups.ProC.OpenNormalSubgroup.quotientProj N
  let S : Subgroup (G ⧸ (N : Subgroup G)) := R.map π.toMonoidHom
  let U : OpenSubgroup G :=
    { toSubgroup := S.comap π.toMonoidHom
      isOpen' := (isOpen_discrete (S : Set (G ⧸ (N : Subgroup G)))).preimage
        π.continuous_toFun }
  have hRU : R ≤ U.toSubgroup := by
    intro r hr
    exact ⟨r, hr, rfl⟩
  let f : U.toSubgroup →ₜ* S :=
    { toMonoidHom :=
        { toFun := fun y => ⟨π y.val, y.property⟩
          map_one' := Subtype.ext (map_one π)
          map_mul' := fun y z => Subtype.ext (map_mul π y.val z.val) }
      continuous_toFun :=
        (π.continuous_toFun.comp continuous_subtypeVal).subtype_mk _ }
  have hQ := HasOpenNormalBasisInClass.quotient_mem
    (FiniteGroupClass.pGroup_formation p) hG N
  have hS : IsPGroup p S := hQ.2.to_subgroup S
  have hFr : frattini S = ⊤ := by
    apply top_unique
    intro s _
    obtain ⟨r, hr, hrs⟩ := s.property
    obtain ⟨y, hy, hyr⟩ := hmin U hRU hr
    apply closedPowerCommutator_le_frattini_of_isPGroup hS
    have hfy : f y = s := by
      apply Subtype.ext
      exact (congrArg π hyr).trans hrs
    exact closedPowerCommutator_map_le p U.toSubgroup f ⟨y, hy, hfy⟩
  have hbot : (⊥ : Subgroup S) = ⊤ :=
    frattini_nongenerating (by rw [hFr, bot_sup_eq])
  let sx : S := ⟨π x, ⟨x, hx, rfl⟩⟩
  have hsx : sx ∈ (⊥ : Subgroup S) := by
    rw [hbot]
    exact Subgroup.mem_top sx
  have hzero : π x = 1 := congrArg Subtype.val (Subgroup.mem_bot.mp hsx)
  exact hzero.trans (map_one π).symm

end ClassFieldTower.ProP
