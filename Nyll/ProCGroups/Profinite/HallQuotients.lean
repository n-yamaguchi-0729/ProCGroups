/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.Profinite.HallComplements
public import Nyll.ProCGroups.ProC.Quotients.ClosedNormal

/-!
# Quotients by normal Hall subgroups

A closed complement of a normal Hall subgroup maps isomorphically onto
the quotient. Its image in every finite quotient is a complement too,
which relies on the coprimality condition.
-/

@[expose] public section

namespace ProCGroups

open FiniteGroupClass ProC ProC.OpenNormalSubgroup
open scoped Pointwise

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] {σ : Set ℕ} {N H : Subgroup G} [N.Normal]

/-- The quotient by a normal σ-Hall subgroup is pro-σᶜ. -/
theorem IsProfiniteHall.proSigma_quotient [T2Space G] [TotallyDisconnectedSpace G]
    (hN : IsProfiniteHall σ N) :
    HasOpenNormalBasisInClass (sigmaGroup σᶜ) (G ⧸ N) := by
  have : IsClosed (N : Set G) := hN.isClosed
  have := totallyDisconnectedSpace_quotient_closedNormal N hN.isClosed
  intro W ho h1
  obtain ⟨U, hu⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one ho h1
  let q : G →ₜ* G ⧸ N := ⟨QuotientGroup.mk' N, QuotientGroup.continuous_mk⟩
  let f := (quotientProj U).comp q
  have hf : Function.Surjective f := (quotientProj_surjective U).comp
    (QuotientGroup.mk'_surjective N)
  let V := OpenNormalSubgroup.ker f
  have hb : N.map (quotientProj V).toMonoidHom = ⊥ := by
    apply (N.map_eq_bot_iff).mpr
    intro x hx
    apply quotientProj_eq_one_iff.mpr
    change quotientProj U (q x) = 1
    rw [show q x = 1 from (QuotientGroup.eq_one_iff _).mpr hx, map_one]
  have hd := hN.index V
  rw [hb, Subgroup.index_bot] at hd
  exact ⟨U, hu, (sigmaGroup σᶜ).mem_of_mulEquiv
    (QuotientGroup.quotientKerEquivOfSurjective f.toMonoidHom hf) ⟨inferInstance, hd⟩⟩

/-- The quotient map identifies any closed complement of a closed normal
subgroup with the quotient as a topological group. -/
noncomputable def complementEquivQuotient (hN : IsClosed (N : Set G))
    (hH : IsClosed (H : Set G)) (hh : N.IsComplement' H) : H ≃ₜ* G ⧸ N := by
  have : CompactSpace H := isCompact_iff_compactSpace.mp hH.isCompact
  let e := hh.symm.QuotientMulEquiv.symm
  exact ContinuousMulEquiv.ofBijectiveCompactToT2 e.toMonoidHom
    (QuotientGroup.continuous_mk.comp continuous_subtypeVal) e.bijective

variable [TotallyDisconnectedSpace G] [T2Space G]

/-- Complementary images in a finite quotient, with no restriction on
the intersection of its kernel with the two factors. -/
theorem IsProfiniteHall.complement_image (hN : IsProfiniteHall σ N)
    (hH : IsClosed (H : Set G)) (hh : N.IsComplement' H) (U : OpenNormalSubgroup G) :
    (N.map (quotientProj U).toMonoidHom).IsComplement'
      (H.map (quotientProj U).toMonoidHom) := by
  have hσ := hN.proSigma_quotient.ofContinuousMulEquiv
    (complementEquivQuotient hN.isClosed hH hh).symm
  have hn := (isProfiniteHall_iff hN.isClosed).mp hN U
  have hd := ((hasOpenNormalBasisInClass_subgroup_iff (sigmaGroup_formation σᶜ)).mp hσ U).2
  apply Subgroup.isComplement'_of_disjoint_and_mul_eq_univ
    (Subgroup.disjoint_of_coprime_natCard (hn.1.coprime_compl hd))
  apply Set.eq_univ_iff_forall.mpr
  intro x
  obtain ⟨g, rfl⟩ := quotientProj_surjective U x
  obtain ⟨⟨n, a⟩, rfl⟩ := hh.2 g
  exact ⟨quotientProj U n.val, Subgroup.mem_map_of_mem _ n.property, quotientProj U a.val,
    Subgroup.mem_map_of_mem _ a.property, (map_mul (quotientProj U) n.val a.val).symm⟩

/-- The closed complements of a normal Hall subgroup are exactly the Hall
subgroups for the complementary set of primes. -/
theorem IsProfiniteHall.isComplement_iff (hN : IsProfiniteHall σ N)
    (hH : IsClosed (H : Set G)) : N.IsComplement' H ↔ IsProfiniteHall σᶜ H := by
  refine ⟨fun hh ↦ (isProfiniteHall_iff hH).mpr fun U ↦ ?_, hN.isComplement⟩
  exact ((isProfiniteHall_iff hN.isClosed).mp hN U).complement (hN.complement_image hH hh U)

end ProCGroups
