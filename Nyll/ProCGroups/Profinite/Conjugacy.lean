/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.FiniteGroups.ConjugateImages
public import Nyll.ProCGroups.ProC.OpenNormalSubgroups.Separation

/-!
# Conjugacy in finite quotients

For two closed subgroups, the existence of a conjugator in a given closed
subset is detected on all finite quotients. This allows the conjugating
elements to be restricted, for example to a normal Hall subgroup.
-/

@[expose] public section

namespace ProCGroups

open ProC ProC.OpenNormalSubgroup

variable {G : Type*} [Group G] {H K : Subgroup G}

variable [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]

/-- Compatible conditions on elements can be imposed in every finite
quotient simultaneously. The ambient compact subset may be prescribed. -/
theorem exists_mem_of_quotient_conditions {L : Set G} (hL : IsClosed L)
    (P : ∀ U : OpenNormalSubgroup G, G ⧸ (U : Subgroup G) → Prop)
    (hne : ∀ U, ∃ g ∈ L, P U (quotientProj U g))
    (hmono : ∀ {U V : OpenNormalSubgroup G}, U ≤ V → ∀ g,
      P U (quotientProj U g) → P V (quotientProj V g)) :
    ∃ g ∈ L, ∀ U, P U (quotientProj U g) := by
  let C (U : OpenNormalSubgroup G) := L ∩ quotientProj U ⁻¹' {g | P U g}
  have hc (U) : IsClosed (C U) :=
    hL.inter ((isClosed_discrete _).preimage (quotientProj U).continuous)
  have hd : Directed (· ⊇ ·) C := fun U V ↦ ⟨U ⊓ V,
    fun g hg ↦ ⟨hg.1, hmono inf_le_left g hg.2⟩,
    fun g hg ↦ ⟨hg.1, hmono inf_le_right g hg.2⟩⟩
  obtain ⟨g, hg⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed
    C hd hne (fun U ↦ (hc U).isCompact) hc
  exact ⟨g, (Set.mem_iInter.mp hg ⊤).1, fun U ↦ (Set.mem_iInter.mp hg U).2⟩

variable [TotallyDisconnectedSpace G]

/-- Containment of subgroups can be tested on finite quotients when
the upper subgroup is closed. -/
theorem subgroup_le_of_quotient_images (hK : IsClosed (K : Set G))
    (h : ∀ U : OpenNormalSubgroup G,
      H.map (quotientProj U).toMonoidHom ≤ K.map (quotientProj U).toMonoidHom) : H ≤ K := by
  intro x hx
  exact (mem_closed_iff_forall_openNormal_quotient hK).mpr fun U ↦
    h U (Subgroup.mem_map_of_mem _ hx)

/-- A prescribed closed set contains a conjugator if its images do so
in every finite continuous quotient. -/
theorem exists_conjugator_of_quotient_images [T2Space G]
    (hH : IsClosed (H : Set G)) (hK : IsClosed (K : Set G))
    {L : Set G} (hL : IsClosed L)
    (h : ∀ U : OpenNormalSubgroup G, ∃ g ∈ quotientProj U '' L,
      (H.map (quotientProj U).toMonoidHom).map (MulAut.conj g).toMonoidHom =
        K.map (quotientProj U).toMonoidHom) :
    ∃ g ∈ L, H.map (MulAut.conj g).toMonoidHom = K := by
  let P (U : OpenNormalSubgroup G) (g : G ⧸ (U : Subgroup G)) :=
    (H.map (quotientProj U).toMonoidHom).map (MulAut.conj g).toMonoidHom =
      K.map (quotientProj U).toMonoidHom
  have hne (U) : ∃ g ∈ L, P U (quotientProj U g) := by
    obtain ⟨_, ⟨g, hg, rfl⟩, he⟩ := h U
    exact ⟨g, hg, he⟩
  have hmono {U V : OpenNormalSubgroup G} (hle : U ≤ V) (g : G)
      (hg : P U (quotientProj U g)) : P V (quotientProj V g) := by
    have he := (map_conjugate H g (quotientProj U).toMonoidHom).trans hg
    have hm := congrArg (Subgroup.map (transition (U := U) (V := V) hle).toMonoidHom) he
    rw [Subgroup.map_map, K.map_map] at hm
    exact (map_conjugate H g (quotientProj V).toMonoidHom).symm.trans hm
  obtain ⟨g, hg, hall⟩ := exists_mem_of_quotient_conditions hL P hne hmono
  have hc : IsClosed ((H.map (MulAut.conj g).toMonoidHom : Subgroup G) : Set G) :=
    (hH.isCompact.image (IsTopologicalGroup.continuous_conj g)).isClosed
  have he (U) := (map_conjugate H g (quotientProj U).toMonoidHom).trans (hall U)
  exact ⟨g, hg, le_antisymm (subgroup_le_of_quotient_images hK fun U ↦ (he U).le)
    (subgroup_le_of_quotient_images hc fun U ↦ (he U).ge)⟩

end ProCGroups
