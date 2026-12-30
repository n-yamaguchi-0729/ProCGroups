/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.Profinite.SylowProduct
public import Nyll.ProCGroups.Generation.Basic

/-!
# Detecting generation by Sylow projections

In a pronilpotent group, a closed subgroup projecting onto a Sylow
factor contains that factor. A subgroup containing one Sylow subgroup
at each prime is dense, since its images in all finite quotients have
index prime to every prime.
-/

@[expose] public section

namespace ProCGroups.ProC

open Generation FiniteGroupClass ProCGroups.ProC.OpenNormalSubgroup

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [TotallyDisconnectedSpace G] {H P : Subgroup G}

/-- A closed subgroup of a profinite group containing a Sylow subgroup
for every prime is the whole group. -/
theorem eq_top_of_contains_sylows (hc : IsClosed (H : Set G))
    (h : ∀ p : ℕ, p.Prime → ∃ P : Subgroup G, IsProfiniteSylow p P ∧ P ≤ H) : H = ⊤ := by
  apply top_unique
  apply subgroup_le_of_quotient_images hc
  intro U
  suffices H.map (quotientProj U).toMonoidHom = ⊤ from this.symm ▸ le_top
  apply Subgroup.index_eq_one.mp
  by_contra hn
  obtain ⟨p, hp, hd⟩ := Nat.exists_prime_and_dvd hn
  obtain ⟨S, hs, hle⟩ := h p hp
  exact hs.index U p hp (fun h' ↦ h' rfl)
    (hd.trans (Subgroup.index_dvd_of_le (Subgroup.map_mono hle)))

variable [T2Space G] {p : ℕ} [Fact p.Prime]

/-- If a closed subgroup of a pronilpotent group projects onto the
`p`-Sylow factor, it contains that factor. -/
theorem sylow_le_of_retraction_surjective (hG : HasOpenNormalBasisInClass nilpotent G)
    (hP : IsProfiniteSylow p P) (hc : IsClosed (H : Set G))
    (hs : Function.Surjective (fun x : H ↦ hP.retraction hG x.val)) : P ≤ H := by
  have : CompactSpace H := hc.isClosedEmbedding_subtypeVal.compactSpace
  have : CompactSpace P := hP.isClosed.isClosedEmbedding_subtypeVal.compactSpace
  obtain ⟨S, hS⟩ := exists_profiniteSylow H p
  have : CompactSpace S := hS.isClosed.isClosedEmbedding_subtypeVal.compactSpace
  let j : S →ₜ* G := ⟨H.subtype.comp S.subtype, continuous_subtypeVal.comp continuous_subtypeVal⟩
  have hj := hS.proP.range (pGroup_formation p).isomClosed (pGroup_formation p).quotientClosed j
  obtain ⟨T, hST, hT⟩ := exists_profiniteSylow_ge hj
  have hSP := hST.trans (hP.normal_iff.mp (hP.normal_of_pronilpotent hG) T hT).le
  let f := (hP.retraction hG).comp (ContinuousMonoidHom.subtype H)
  have he := hS.map_eq_top hP.proP f hs
  intro x hx
  obtain ⟨y, hy, hyx⟩ := he.ge (Subgroup.mem_top (⟨x, hx⟩ : P))
  have hyP : y.val ∈ P := hSP ⟨⟨y, hy⟩, rfl⟩
  have hxy : (⟨y.val, hyP⟩ : P) = ⟨x, hx⟩ :=
    (hP.retraction_self hG ⟨y.val, hyP⟩).symm.trans hyx
  have hyx' : y.val = x := congrArg Subtype.val hxy
  exact hyx' ▸ y.property

end ProCGroups.ProC
