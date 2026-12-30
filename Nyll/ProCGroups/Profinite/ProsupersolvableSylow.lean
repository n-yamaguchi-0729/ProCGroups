/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.Profinite.SmallNormalQuotients
public import Nyll.ProCGroups.Profinite.HallQuotients
public import Nyll.ProCGroups.Profinite.Sylow
public import Nyll.ProCGroups.FiniteGeneration.OpenSubgroups
public import Mathlib.Topology.Algebra.IsUniformGroup.DiscreteSubgroup

/-!
# Sylow subgroups of finitely generated prosupersolvable groups

For each prime there is a single open subgroup retracting onto every
Sylow subgroup at that prime. The construction of the retractions uses
no restrictions on the set of prime divisors of the group order.
-/

@[expose] public section

namespace ProCGroups

open ProC FiniteGroupClass FiniteGeneration

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G]
  {p : ℕ} [Fact p.Prime] {P : Subgroup G}

/-- Every Sylow subgroup of a prosupersolvable group is a continuous
retract of the kernel of the quotients of order strictly less than `p`. -/
theorem IsProfiniteSylow.exists_retraction_of_prosupersolvable
    (hP : IsProfiniteSylow p P) (hG : HasOpenNormalBasisInClass supersolvable G) :
    ∃ r : smallQuotientKernel p G →ₜ* P, ∀ x : P,
      r (Subgroup.inclusion (le_smallQuotientKernel_of_pro_p hP.proP) x) = x := by
  let B := smallQuotientKernel p G
  have hc : IsClosed (B : Set G) := isClosed_smallQuotientKernel p
  have : CompactSpace B := isCompact_iff_compactSpace.mp hc.isCompact
  have hl : P ≤ B := le_smallQuotientKernel_of_pro_p hP.proP
  have hs : IsProfiniteHall {p} (P.subgroupOf B) := IsProfiniteHall.subgroupOf hP hc hl
  obtain ⟨K, hn, hk⟩ := exists_normal_complement_smallQuotientKernel (p := p) hG
  let e : P.subgroupOf B ≃ₜ* B ⧸ K :=
    complementEquivQuotient hk.isClosed hs.isClosed (hs.isComplement hk).symm
  let d : P.subgroupOf B ≃ₜ* P := Subgroup.subgroupOfContinuousMulEquivOfLe hl
  let r : B →ₜ* P := ⟨d.toMonoidHom.comp (e.symm.toMonoidHom.comp (QuotientGroup.mk' K)),
    d.continuous.comp (e.symm.continuous.comp QuotientGroup.continuous_mk)⟩
  refine ⟨r, fun x ↦ ?_⟩
  change d (e.symm (e (d.symm x))) = x
  rw [e.symm_apply_apply, d.apply_symm_apply]

/-- **Ribes–Zalesskii, Proposition 2.8.12.** Every Sylow subgroup of a
finitely generated prosupersolvable group is finitely generated. -/
theorem IsProfiniteSylow.finitelyGenerated_of_prosupersolvable
    (hP : IsProfiniteSylow p P) (hG : HasOpenNormalBasisInClass supersolvable G)
    (hg : TopologicallyFinitelyGenerated G) : TopologicallyFinitelyGenerated P := by
  obtain ⟨r, hr⟩ := hP.exists_retraction_of_prosupersolvable hG
  exact topologicallyFinitelyGenerated_of_continuousSurjective r
    (fun x ↦ ⟨_, hr x⟩)
    (topologicallyFinitelyGenerated_openSubgroup hg
      ⟨smallQuotientKernel p G, isOpen_smallQuotientKernel p hg⟩)

end ProCGroups
