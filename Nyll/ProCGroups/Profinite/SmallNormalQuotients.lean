/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.Profinite.Prosupersolvable
public import Nyll.ProCGroups.Profinite.HallSubgroups
public import Nyll.ProCGroups.Profinite.NormalHall
public import Nyll.ProCGroups.FiniteGroups.SupersolvableComplement

/-!
# Small normal quotients and normal p-complements

The intersection of all open normal subgroups of index less than `p`
contains all pro-p subgroups. For a prosupersolvable group it admits
a normal p-complement, even without finite generation.
-/

@[expose] public section

namespace ProCGroups

open ProC ProC.OpenNormalSubgroup FiniteGroupClass FiniteGeneration

variable (p : ℕ) (G : Type*) [Group G] [TopologicalSpace G]

/-- The elements invisible in every continuous finite quotient of order less than `p`. -/
def smallQuotientKernel : Subgroup G :=
  sInf {N : Subgroup G | IsOpen (N : Set G) ∧ N.Normal ∧ N.index < p}

/-- This intersection is normal. -/
instance smallQuotientKernel_normal : (smallQuotientKernel p G).Normal := by
  rw [smallQuotientKernel, sInf_eq_iInf]
  exact Subgroup.normal_iInf_normal fun _ ↦ Subgroup.normal_iInf_normal fun hN ↦ hN.2.1

variable {G} [IsTopologicalGroup G] [CompactSpace G]

omit [CompactSpace G] in
/-- This intersection is closed. -/
theorem isClosed_smallQuotientKernel : IsClosed (smallQuotientKernel p G : Set G) := by
  rw [smallQuotientKernel, sInf_eq_iInf, Subgroup.coe_iInf]
  exact isClosed_iInter fun N ↦ by
    rw [Subgroup.coe_iInf]
    exact isClosed_iInter fun hN ↦ N.isClosed_of_isOpen hN.1

/-- Finite generation makes the intersection open. -/
theorem isOpen_smallQuotientKernel (hg : TopologicallyFinitelyGenerated G) :
    IsOpen (smallQuotientKernel p G : Set G) := by
  apply FiniteGeneration.Subgroup.isOpen_sInf_of_finite
  · apply (finite_openSubgroupsOfIndexLE_of_hasFiniteOpenSubgroupsOfIndex
      (hasFiniteOpenSubgroupsOfIndex_of_topologicallyFinitelyGenerated hg) p).subset
    exact fun N h ↦ ⟨h.1, N.quotient_finite_of_isOpen h.1, h.2.2.le⟩
  · exact fun _ h ↦ h.1

variable {p} [Fact p.Prime] [TotallyDisconnectedSpace G]

/-- All pro-p subgroups are killed in quotients of order less than `p`. -/
theorem le_smallQuotientKernel_of_pro_p {P : Subgroup G} (h : HasPGroupOpenNormalBasis p P) :
    P ≤ smallQuotientKernel p G := by
  apply le_sInf
  intro N hN
  obtain ⟨ho, hn, hi⟩ := hN
  let U : OpenNormalSubgroup G := ⟨⟨N, ho⟩, hn⟩
  have := N.quotient_finite_of_isOpen ho
  have : DiscreteTopology (G ⧸ (U : Subgroup G)) := QuotientGroup.discreteTopology ho
  let q := quotientProj U
  let D := P.map q.toMonoidHom
  have hD : IsPGroup p D := by
    change HasOpenNormalBasisInClass (pGroup p) P at h
    rw [← sigmaGroup_singleton_eq_pGroup] at h
    exact ((sigmaGroup_singleton_iff_pGroup p D).mp
      ⟨inferInstance, isSigmaNumber_of_proSigma h q (quotientProj_surjective U)⟩).2
  have he : D = ⊥ := by
    apply Subgroup.card_eq_one.mp
    exact hD.card_eq_or_dvd.resolve_right fun hd ↦ hi.not_ge
      (Nat.le_of_dvd (Nat.pos_of_ne_zero Subgroup.index_ne_zero_of_finite)
        (dvd_trans hd D.card_subgroup_dvd_card))
  exact fun x hx ↦ quotientProj_eq_one_iff.mp ((P.map_eq_bot_iff.mp he) hx)

variable [T2Space G]

/-- In any prosupersolvable group the kernel of all quotients of order
less than `p` has a normal p-complement. -/
theorem exists_normal_complement_smallQuotientKernel
    (hG : HasOpenNormalBasisInClass supersolvable G) :
    letI : CompactSpace (smallQuotientKernel p G) :=
      isCompact_iff_compactSpace.mp (isClosed_smallQuotientKernel p).isCompact
    ∃ K : Subgroup (smallQuotientKernel p G), K.Normal ∧ IsProfiniteHall {p}ᶜ K := by
  let B := smallQuotientKernel p G
  have hc : IsClosed (B : Set G) := isClosed_smallQuotientKernel p
  have : CompactSpace B := isCompact_iff_compactSpace.mp hc.isCompact
  apply exists_normal_profiniteHall_iff.mpr
  intro V
  obtain ⟨U, f, hf, _⟩ := exists_ambient_quotient_factor hc V
  have hQ : IsSupersolvable (G ⧸ (U : Subgroup G)) :=
    (HasOpenNormalBasisInClass.quotient_mem supersolvable_formation hG U).2
  have hb (N : Subgroup (G ⧸ (U : Subgroup G))) (hn : N.Normal) (hi : N.index < p) :
      B.map (quotientProj U).toMonoidHom ≤ N := by
    apply Subgroup.map_le_iff_le_comap.mpr
    exact sInf_le ⟨(isOpen_discrete _).preimage (quotientProj U).continuous,
      hn.comap _, (N.index_comap_of_surjective (quotientProj_surjective U)).trans_lt hi⟩
  obtain ⟨L, hn, hl⟩ := hQ.exists_normal_complement_of_small_quotients hb
  exact ⟨L.map f, hn.map f hf, hl.map f hf⟩

end ProCGroups
