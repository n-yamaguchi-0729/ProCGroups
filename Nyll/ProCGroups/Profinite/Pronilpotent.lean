/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.Profinite.Sylow
public import Mathlib.GroupTheory.Nilpotent

/-!
# Pronilpotence and uniqueness of Sylow subgroups

Normality and uniqueness of Sylow subgroups are equivalent even for
individual primes. Normality for every prime characterizes pronilpotence.
-/

@[expose] public section

namespace ProCGroups

open FiniteGroupClass ProC ProC.OpenNormalSubgroup

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G]
  {p : ℕ} [Fact p.Prime] {H K : Subgroup G}

/-- A profinite Sylow subgroup is normal exactly when it is unique. -/
theorem IsProfiniteSylow.normal_iff (hH : IsProfiniteSylow p H) :
    H.Normal ↔ ∀ K, IsProfiniteSylow p K → K = H := by
  constructor
  · intro hn K hk
    obtain ⟨g, hg⟩ := hH.conjugate hk
    exact hg.symm.trans (Subgroup.Normal.map_conj_eq H g)
  · intro h
    exact Subgroup.normal_iff_map_conj_eq.mpr fun g ↦ h _
      (IsProfiniteHall.map hH
        ⟨(MulAut.conj g).toMonoidHom, IsTopologicalGroup.continuous_conj g⟩
        (MulAut.conj g).surjective)

/-- Every Sylow subgroup of a pronilpotent group is normal. -/
theorem IsProfiniteSylow.normal_of_pronilpotent
    (hH : IsProfiniteSylow p H) (h : HasOpenNormalBasisInClass nilpotent G) : H.Normal := by
  let eq (U : OpenNormalSubgroup G) (K : Subgroup G) (hk : IsProfiniteSylow p K) :
      K.map (quotientProj U).toMonoidHom = H.map (quotientProj U).toMonoidHom := by
    have : Group.IsNilpotent (G ⧸ (U : Subgroup G)) :=
      (h.hasAllOpenNormalQuotientsInClass_of_basis_of_quotientClosed
        nilpotent_isomClosed nilpotent_quotientClosed U).2
    obtain ⟨P, hP⟩ := (isProfiniteSylow_iff hH.isClosed).mp hH U
    obtain ⟨Q, hQ⟩ := (isProfiniteSylow_iff hk.isClosed).mp hk U
    have := Sylow.unique_of_normal P inferInstance
    exact hQ.symm.trans ((congrArg Sylow.toSubgroup (Subsingleton.elim Q P)).trans hP)
  apply hH.normal_iff.mpr
  intro K hk
  exact le_antisymm (subgroup_le_of_quotient_images hH.isClosed fun U ↦ (eq U K hk).le)
    (subgroup_le_of_quotient_images hk.isClosed fun U ↦ (eq U K hk).ge)

/-- **Ribes–Zalesskii, Proposition 2.3.8.** Pronilpotence is equivalent
to having exactly one profinite Sylow subgroup for each prime. -/
theorem pronilpotent_iff_unique_sylow :
    HasOpenNormalBasisInClass nilpotent G ↔
      ∀ (p : ℕ) [Fact p.Prime], ∃! H : Subgroup G, IsProfiniteSylow p H := by
  constructor
  · intro h p hp
    obtain ⟨H, hH⟩ := exists_profiniteSylow G p
    exact ⟨H, hH, hH.normal_iff.mp (hH.normal_of_pronilpotent h)⟩
  · intro h W ho h1
    obtain ⟨U, hu⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one ho h1
    refine ⟨U, hu, inferInstance, ?_⟩
    apply (Group.isNilpotent_of_finite_tfae.out 4 1).mp
    intro p hp P
    obtain ⟨H, hH, huniq⟩ := h p
    have hn := (hH.normal_iff.mpr huniq).map (quotientProj U).toMonoidHom
      (quotientProj_surjective U)
    obtain ⟨Q, hQ⟩ := (isProfiniteSylow_iff hH.isClosed).mp hH U
    have := Sylow.unique_of_normal Q (hQ.symm ▸ hn)
    rw [Subsingleton.elim P Q, hQ]
    exact hn

omit [T2Space G] in
/-- A Sylow subgroup surjects onto every continuous pro-p quotient. -/
theorem IsProfiniteSylow.map_eq_top {L : Type*} [Group L] [TopologicalSpace L]
    [IsTopologicalGroup L] [T2Space L] [CompactSpace L] [TotallyDisconnectedSpace L]
    (hH : IsProfiniteSylow p H) (h : HasOpenNormalBasisInClass (pGroup p) L)
    (f : G →ₜ* L) (hf : Function.Surjective f) : H.map f.toMonoidHom = ⊤ := by
  apply (IsProfiniteHall.map hH f hf).eq_of_le _ le_top
  rw [← sigmaGroup_singleton_eq_pGroup] at h
  apply (hasOpenNormalBasisInClass_subgroup_iff (sigmaGroup_formation {p})).mpr
  intro U
  rw [Subgroup.map_top_of_surjective _ (quotientProj_surjective U)]
  exact (sigmaGroup_subgroupClosed {p}) _ (h.quotient_mem (sigmaGroup_formation {p}) U)

end ProCGroups
