/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.Topology.Algebra.IsUniformGroup.DiscreteSubgroup
public import Nyll.GaloisCohomology.Dimension.ClosedSubgroup
public import Nyll.GaloisCohomology.Dimension.Extension.SylowReduction

/-!
# Reduction of the lower dimension bound to pro-p quotients

Pull the extension back along a Sylow subgroup of its quotient. Restriction
along the induced kernel isomorphism transports the hypotheses on the top
cohomology group. This is the reduction in Ribes–Zalesskii, Proposition 7.4.2(b).
-/

@[expose] public section

namespace ContinuousCohomology

open TopRep ProCGroups ProCGroups.ProC ClassFieldTower.Cohomology

universe u

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G]
variable {p : ℕ} [Fact p.Prime]

/-- The lower bound for extensions with pro-p quotient implies the same bound
for arbitrary profinite quotients, with either hypothesis on the kernel. -/
theorem pDimension_add_le_of_proP_reduction (K : Subgroup G) [K.Normal]
    (hK : IsClosed (K : Set G)) {n m : ℕ}
    (hn : pDimension K p = ↑n) (hm : pDimension (G ⧸ K) p = ↑m)
    (ht : Nontrivial (continuousCohomology n (trivialIntegralZModPLifted p K)))
    (hf : Finite (continuousCohomology n (trivialIntegralZModPLifted p K)) ∨
      K ≤ Subgroup.center G)
    (hstep : ∀ {L : Type u} [Group L] [TopologicalSpace L] [IsTopologicalGroup L]
      [CompactSpace L] [T2Space L] [TotallyDisconnectedSpace L] (N : Subgroup L) [N.Normal],
      IsClosed (N : Set L) → HasOpenNormalBasisInClass (FiniteGroupClass.pGroup p) (L ⧸ N) →
      pDimension N p = ↑n → pDimension (L ⧸ N) p = ↑m →
      Nontrivial (continuousCohomology n (trivialIntegralZModPLifted p N)) →
      (Finite (continuousCohomology n (trivialIntegralZModPLifted p N)) ∨
        N ≤ Subgroup.center L) → ↑(n + m) ≤ pDimension L p) :
    ↑(n + m) ≤ pDimension G p := by
  obtain ⟨U, hU, hle, hpro, hd⟩ := exists_subgroup_proP_quotient (p := p) K hK
  have : CompactSpace U := hU.isClosedEmbedding_subtypeVal.compactSpace
  have hc : IsClosed (K.subgroupOf U : Set U) := hK.preimage continuous_subtypeVal
  let e := Subgroup.subgroupOfContinuousMulEquivOfLe hle
  have hb := restriction_equiv_bijective e (trivialIntegralZModPLifted p K) n
  refine le_trans (hstep (K.subgroupOf U) hc hpro ((pDimension_congr e p).trans hn)
    (hd.trans hm) hb.injective.nontrivial ?_) (pDimension_closedSubgroup_le U hU p)
  rcases hf with hfin | hcenter
  · exact Or.inl (Finite.of_surjective _ hb.surjective)
  · right
    intro x hx
    exact Subgroup.mem_center_iff.mpr fun y ↦
      Subtype.ext (Subgroup.mem_center_iff.mp (hcenter hx) y.val)

end ContinuousCohomology
