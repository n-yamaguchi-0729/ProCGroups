/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.NormalSubgroups.SimpleRank.PrimeCharacters
public import Nyll.ProCGroups.Profinite.Frattini

/-!
# Prime rank and the Frattini quotient

Each maximal open subgroup of a pro-p group is the kernel of a
continuous quotient onto the group of order p. The simple quotient
construction thus gives coordinates on the entire Frattini quotient.
-/

@[expose] public section

namespace ProCGroups.Frattini

open ClassFieldTower.ProP ProC ProC.OpenNormalSubgroup FiniteGroupClass NormalSubgroups

variable {p : ℕ} [Fact p.Prime] {G : Type*} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] [CompactSpace G]

/-- A maximal open subgroup of a pro-p group is the kernel of a
surjective character with values in the prime field. -/
theorem mem_primeKernels_of_maximal_open (hG : HasPGroupOpenNormalBasis p G)
    {M : Subgroup G} (ho : IsOpen (M : Set G)) (hm : IsCoatom M) :
    M ∈ simpleKernels (Multiplicative (ZMod p)) G := by
  let U := OpenNormalSubgroup.normalCore (⟨M, ho⟩ : OpenSubgroup G)
  let q := QuotientGroup.mk' (U : Subgroup G)
  have hk : q.ker ≤ M := by
    rw [show q.ker = (U : Subgroup G) from QuotientGroup.ker_mk' _]
    exact OpenNormalSubgroup.normalCore_le ⟨M, ho⟩
  have hq : Function.Surjective q := QuotientGroup.mk'_surjective _
  have hp : IsPGroup p (G ⧸ (U : Subgroup G)) :=
    (HasOpenNormalBasisInClass.quotient_mem (pGroup_formation p) hG U).2
  have hN := isCoatom_map_of_ker_le hq hm hk
  have : (M.map q).Normal := isCoatom_normal_of_isPGroup hp hN
  let r := QuotientGroup.mk' (M.map q)
  let e := mulEquivOfPrimeCardEq (card_quotient_eq_prime_of_isCoatom_isPGroup hp hN)
    (card_primeCyclic p)
  let f := e.toMonoidHom.comp r
  have hf : Function.Surjective f := e.surjective.comp (QuotientGroup.mk'_surjective _)
  refine ⟨⟨f.comp q, (continuous_of_discreteTopology (f := f)).comp
    (quotientProj U).continuous⟩, hf.comp hq, ?_⟩
  have he : f.ker = M.map q :=
    (MonoidHom.ker_comp_of_injective r e.toMonoidHom e.injective).trans
      (QuotientGroup.ker_mk' _)
  change f.ker.comap q = M
  rw [he, Subgroup.comap_map_eq_self hk]

/-- The intersection of the open kernels with quotient cyclic of order
p agrees with the Frattini subgroup of a pro-p group. -/
theorem simpleResidual_eq_of_proP [T2Space G] [TotallyDisconnectedSpace G]
    (hG : HasPGroupOpenNormalBasis p G) :
    simpleResidual (Multiplicative (ZMod p)) G = profiniteFrattini G := by
  refine le_antisymm (fun x hx ↦ mem_iff_forall_maximal_open.mpr fun M ho hm ↦ ?_) ?_
  · exact Subgroup.mem_sInf.mp hx M (mem_primeKernels_of_maximal_open hG ho hm)
  intro x hx
  apply mem_simpleResidual_iff.mpr
  intro f _
  exact closedPowerCommutator_le_character_ker f
    (profiniteFrattini_le_closedPowerCommutator hG hx)

/-- The basis of independent prime quotients gives a Frattini cover
onto an unrestricted product of cyclic groups. -/
theorem ker_primePowerProjection [T2Space G] [TotallyDisconnectedSpace G]
    (hG : HasPGroupOpenNormalBasis p G) :
    (simplePowerProjection (Multiplicative (ZMod p)) G).toMonoidHom.ker =
      profiniteFrattini G := by
  have := isSimpleGroup_primeCyclic p
  exact (ker_simplePowerProjection _ _).trans (simpleResidual_eq_of_proP hG)

end ProCGroups.Frattini
