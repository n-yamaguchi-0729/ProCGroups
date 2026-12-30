/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.FiniteGroups.Hall
public import Nyll.ProCGroups.ProC.OpenNormalSubgroups.ProCGroup
public import Nyll.ProCGroups.ProC.OpenNormalSubgroups.Separation

/-!
# Hall and Sylow subgroups of profinite groups

A closed subgroup is a σ-Hall subgroup when it is pro-σ and its index
is supported outside σ. For the latter condition we test the indices
in all finite continuous quotients by open normal subgroups.
-/

@[expose] public section

namespace ProCGroups

open FiniteGroupClass ProC ProC.OpenNormalSubgroup

universe u v

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {H K : Subgroup G} {σ : Set ℕ}

/-- The finite images in the ambient group detect the pro-`C` property
of a subgroup with the subspace topology, even if it is not closed. -/
theorem hasOpenNormalBasisInClass_subgroup_iff [CompactSpace G] [TotallyDisconnectedSpace G]
    {C : FiniteGroupClass.{u}} (hC : Formation C) :
    HasOpenNormalBasisInClass C H ↔
      ∀ U : OpenNormalSubgroup G, C (H.map (quotientProj U).toMonoidHom) := by
  let f (U : OpenNormalSubgroup G) : H →ₜ* G ⧸ (U : Subgroup G) :=
    ⟨(quotientProj U).toMonoidHom.comp H.subtype,
      (quotientProj U).continuous.comp continuous_subtypeVal⟩
  have he (U : OpenNormalSubgroup G) :
      (f U).toMonoidHom.range = H.map (quotientProj U).toMonoidHom := by
    change ((quotientProj U).toMonoidHom.comp H.subtype).range = _
    rw [MonoidHom.range_eq_map, ← Subgroup.map_map, ← MonoidHom.range_eq_map,
      Subgroup.range_subtype]
  constructor
  · intro h U
    rw [← he]
    exact C.mem_of_mulEquiv (QuotientGroup.quotientKerEquivRange (f U).toMonoidHom)
      (h.quotient_mem hC (OpenNormalSubgroup.ker (f U)))
  · intro h W ho h1
    obtain ⟨O, hoG, rfl⟩ : ∃ O : Set G, IsOpen O ∧ H.subtype ⁻¹' O = W :=
      isOpen_induced_iff.mp ho
    obtain ⟨U, hu⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one
      hoG (show (1 : G) ∈ O from h1)
    refine ⟨OpenNormalSubgroup.ker (f U), fun x hx ↦ hu (quotientProj_eq_one_iff.mp
      (show quotientProj U x.val = 1 from hx)), ?_⟩
    exact C.mem_of_mulEquiv (QuotientGroup.quotientKerEquivRange (f U).toMonoidHom).symm
      (by rw [he]; exact h U)

variable [CompactSpace G]

/-- A closed pro-σ subgroup whose index has no prime divisor in σ. -/
structure IsProfiniteHall (σ : Set ℕ) (H : Subgroup G) : Prop where
  /-- The subgroup is topologically closed. -/
  isClosed : IsClosed (H : Set G)
  /-- Its order has prime support inside σ. -/
  proSigma : HasOpenNormalBasisInClass (sigmaGroup σ) H
  /-- Its index has prime support outside σ. -/
  index : ∀ U : OpenNormalSubgroup G,
    IsSigmaNumber σᶜ (H.map (quotientProj U).toMonoidHom).index

/-- A profinite Sylow subgroup is a Hall subgroup for a singleton prime set. -/
abbrev IsProfiniteSylow (p : ℕ) (H : Subgroup G) : Prop :=
  IsProfiniteHall {p} H

variable [TotallyDisconnectedSpace G]

/-- **Ribes–Zalesskii, Lemma 2.3.4(b).** A closed subgroup is Hall
exactly when all its open-normal quotient images are Hall. -/
theorem isProfiniteHall_iff (hc : IsClosed (H : Set G)) :
    IsProfiniteHall σ H ↔
      ∀ U : OpenNormalSubgroup G, IsFiniteHall σ (H.map (quotientProj U).toMonoidHom) := by
  constructor
  · intro h U
    exact ⟨((hasOpenNormalBasisInClass_subgroup_iff
      (sigmaGroup_formation σ)).mp h.proSigma U).2, h.index U⟩
  · intro h
    exact ⟨hc, (hasOpenNormalBasisInClass_subgroup_iff (sigmaGroup_formation σ)).mpr
      (fun U ↦ ⟨inferInstance, (h U).1⟩), fun U ↦ (h U).2⟩

/-- Images of a profinite Hall subgroup in finite discrete quotients. -/
theorem IsProfiniteHall.finite_image {L : Type v} [Group L] [TopologicalSpace L]
    [Finite L] [DiscreteTopology L] (h : IsProfiniteHall σ H)
    (f : G →ₜ* L) (hf : Function.Surjective f) : IsFiniteHall σ (H.map f.toMonoidHom) := by
  let U := OpenNormalSubgroup.ker f
  let e : G ⧸ (U : Subgroup G) ≃* L :=
    QuotientGroup.quotientKerEquivOfSurjective f.toMonoidHom hf
  have ht := ((isProfiniteHall_iff h.isClosed).mp h U).map e.toMonoidHom e.surjective
  rw [Subgroup.map_map] at ht
  exact ht

/-- Hall subgroups pass to continuous epimorphisms of profinite groups. -/
theorem IsProfiniteHall.map {L : Type v} [Group L] [TopologicalSpace L]
    [IsTopologicalGroup L] [T2Space L] [CompactSpace L] [TotallyDisconnectedSpace L]
    (h : IsProfiniteHall σ H) (f : G →ₜ* L) (hf : Function.Surjective f) :
    IsProfiniteHall σ (H.map f.toMonoidHom) := by
  apply (isProfiniteHall_iff (h.isClosed.isCompact.image f.continuous).isClosed).mpr
  intro U
  rw [Subgroup.map_map]
  exact h.finite_image ((quotientProj U).comp f) ((quotientProj_surjective U).comp hf)

/-- A profinite Hall subgroup is maximal among closed pro-σ subgroups. -/
theorem IsProfiniteHall.eq_of_le (h : IsProfiniteHall σ H)
    (hK : HasOpenNormalBasisInClass (sigmaGroup σ) K) (hle : H ≤ K) : H = K := by
  refine le_antisymm hle fun x hx ↦ (mem_closed_iff_forall_openNormal_quotient h.isClosed).mpr ?_
  intro U
  have he := ((isProfiniteHall_iff h.isClosed).mp h U).eq_of_le
    (((hasOpenNormalBasisInClass_subgroup_iff (sigmaGroup_formation σ)).mp hK U).2)
    (Subgroup.map_mono hle)
  exact (show quotientProj U x ∈ H.map (quotientProj U).toMonoidHom from
    he.symm ▸ (Subgroup.mem_map_of_mem _ hx))

end ProCGroups
