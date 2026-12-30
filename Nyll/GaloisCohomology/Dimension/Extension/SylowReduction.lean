/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.GaloisCohomology.Dimension.Sylow
public import Nyll.GaloisCohomology.Dimension.Equivalence
public import Nyll.GaloisCohomology.Topology.TotallyDisconnectedQuotients
public import Nyll.ProCGroups.Order.ProcyclicQuotients
public import Nyll.ProCGroups.Profinite.SylowProduct
public import Nyll.ProCGroups.Topologies.QuotientMaps

/-!
# Sylow reduction for a closed normal subgroup

For the central extension argument of Ribes–Zalesskii, Proposition 7.4.2(b),
one can replace the quotient by a pro-p group without changing its
p-dimension. Within a closed central kernel, projection onto a Sylow
factor gives a continuous retraction.
-/

@[expose] public section

noncomputable section

namespace ContinuousCohomology

open ProCGroups ProCGroups.ProC

universe u

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G]
variable {p : ℕ} [Fact p.Prime]

/-- The inverse image of a Sylow subgroup in the quotient retains its p-dimension. -/
theorem exists_subgroup_proP_quotient (K : Subgroup G) [K.Normal] (hK : IsClosed (K : Set G)) :
    ∃ U : Subgroup G, IsClosed (U : Set G) ∧ K ≤ U ∧
      HasOpenNormalBasisInClass (FiniteGroupClass.pGroup p) (U ⧸ K.subgroupOf U) ∧
      pDimension (U ⧸ K.subgroupOf U) p = pDimension (G ⧸ K) p := by
  have : TotallyDisconnectedSpace (G ⧸ K) := QuotientGroup.totallyDisconnectedSpace_of_isClosed K hK
  obtain ⟨P, hP⟩ := exists_profiniteSylow (G ⧸ K) p
  let q := ContinuousMonoidHom.quotientMk K
  let U := P.comap q.toMonoidHom
  have hU : IsClosed (U : Set G) := hP.isClosed.preimage q.continuous
  have : CompactSpace U := hU.isClosedEmbedding_subtypeVal.compactSpace
  have hKU : K ≤ U := by
    intro x hx
    change q x ∈ P
    rw [show q x = 1 from (QuotientGroup.eq_one_iff x).mpr hx]
    exact P.one_mem
  let f : U →ₜ* P := ContinuousMonoidHom.restrictPreimage q P
  have hs : Function.Surjective f :=
    ContinuousMonoidHom.restrictPreimage_surjective q (QuotientGroup.mk'_surjective K) P
  have hk : f.toMonoidHom.ker = K.subgroupOf U := by
    ext x
    exact (ContinuousMonoidHom.restrictPreimage_eq_one_iff (f := q) (H := P) (x := x)).trans
      (QuotientGroup.eq_one_iff x.val)
  let e := ContinuousMonoidHom.quotientContinuousMulEquivOfSurjective f hs hk
  exact ⟨U, hU, hKU, hP.proP.ofContinuousMulEquiv e.symm,
    (pDimension_congr e p).trans (pDimension_eq_sylow hP).symm⟩

/-- Every Sylow subgroup of a closed central subgroup is a continuous retract of it. -/
theorem exists_sylow_retraction_of_le_center (K : Subgroup G) (hK : IsClosed (K : Set G))
    (hc : K ≤ Subgroup.center G) {P : Subgroup K} (hP : IsProfiniteSylow p P) :
    ∃ r : K →ₜ* P, ∀ x : P, r x.val = x := by
  have : CompactSpace K := hK.isClosedEmbedding_subtypeVal.compactSpace
  have hn : HasOpenNormalBasisInClass FiniteGroupClass.nilpotent K := by
    apply pronilpotent_iff_unique_sylow.mpr
    intro q hq
    obtain ⟨S, hS⟩ := exists_profiniteSylow K q
    refine ⟨S, hS, hS.normal_iff.mp (Subgroup.normal_of_le_center ?_)⟩
    intro x _
    exact Subgroup.mem_center_iff.mpr fun y ↦
      Subtype.ext (Subgroup.mem_center_iff.mp (hc x.property) y.val)
  exact ⟨hP.retraction hn, hP.retraction_self hn⟩

end ContinuousCohomology
