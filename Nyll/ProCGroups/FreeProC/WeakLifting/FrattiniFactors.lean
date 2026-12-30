/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.FiniteGroups.NilpotentVariety
public import Nyll.ProCGroups.FreeProC.Lifting.KernelPermanence
public import Nyll.ProCGroups.FreeProC.PerfectKernel.DiscreteQuotients
public import Nyll.ProCGroups.FreeProC.WeakLifting.ChiefKernel
public import Nyll.ProCGroups.Profinite.FrattiniLimits

/-!
# Finite chief kernels inside the profinite Frattini subgroup
-/

@[expose] public section

namespace ProCGroups.Frattini

open ClassFieldTower.ProP FiniteGroupClass LocalWeight ProC

universe u

variable {A : Type u} [Group A] [TopologicalSpace A] [IsTopologicalGroup A]
    [CompactSpace A] [TotallyDisconnectedSpace A]
    {N : Subgroup A} [Finite N]

/-- Every finite subgroup of the Frattini subgroup of a profinite
group is nilpotent. -/
theorem isNilpotent_of_finite_le (h : N ≤ profiniteFrattini A) : Group.IsNilpotent N := by
  have : DiscreteTopology N := Finite.instDiscreteTopology
  have hc := (Set.toFinite (N : Set A)).isClosed
  have hn := (pronilpotent A).of_le_isClosed nilpotent_subgroupClosed h hc
  exact ((hasOpenNormalBasisInClass_iff_mem_of_discrete nilpotent_formation).mp hn).2

/-- A finite minimal normal subgroup lying in the Frattini subgroup
is abelian. -/
theorem isMulCommutative_of_chief_le [N.Normal] (hs : IsChiefStep N ⊥)
    (h : N ≤ profiniteFrattini A) : IsMulCommutative N := by
  have := isNilpotent_of_finite_le h
  exact hs.isMulCommutative_of_isSolvable

end ProCGroups.Frattini
