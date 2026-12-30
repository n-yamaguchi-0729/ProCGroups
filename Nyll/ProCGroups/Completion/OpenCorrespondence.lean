/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.Completion.Closure
public import Nyll.ProCGroups.Completion.DenseQuotients

/-!
# Open subgroups of the pro-C completion

Closure and pullback give inverse lattice isomorphisms. The same
argument preserves normality, relative indices and quotient groups.
-/

@[expose] public section

noncomputable section

namespace ProCGroups.Completion

open FiniteGroupClass ProC

universe u

variable {C : FiniteGroupClass.{u}} (hC : C.Formation) {G : Type u} [Group G]

/-- An open subgroup is exactly the pullback of its image closure. -/
theorem comap_closure_map_of_open {K : Subgroup G} (hk : hC.quotients.IsOpenSubgroup K) :
    (K.map (canonicalHom hC G)).topologicalClosure.comap (canonicalHom hC G) = K := by
  rw [comap_closure_map]
  exact le_antisymm (sInf_le ⟨hk, le_rfl⟩) (hC.quotients.le_proCClosure K)

/-- The image closure of an open subgroup is open in the completion. -/
theorem isOpen_closure_map {K : Subgroup G} (hk : hC.quotients.IsOpenSubgroup K) :
    IsOpen ((K.map (canonicalHom hC G)).topologicalClosure : Set (proCCompletion C hC G)) := by
  obtain ⟨N, hn, hnk⟩ := hk
  obtain ⟨U, rfl⟩ := exists_comap_openNormal hC hn
  apply Subgroup.isOpen_mono _ (openNormalSubgroup_isOpen U)
  have h := Subgroup.topologicalClosure_mono
    (Subgroup.map_mono (f := canonicalHom hC G) hnk)
  rwa [closure_map_comap _ (denseRange_canonicalHom hC G) (openNormalSubgroup_isOpen U)] at h

/-- **Ribes–Zalesskii, Proposition 3.2.2(a,e).** The open subgroup
lattice of the full pro-`C` topology is isomorphic to the open subgroup
lattice of the completion. Residuality is unnecessary. -/
def openSubgroupEquiv (G : Type u) [Group G] :
    @OpenSubgroup G _ (proCTopology hC G) ≃o OpenSubgroup (proCCompletion C hC G) := by
  let := proCTopology hC G
  let ι := canonicalHom hC G
  let E (U : OpenSubgroup G) : OpenSubgroup (proCCompletion C hC G) :=
    ⟨(U.toSubgroup.map ι).topologicalClosure, isOpen_closure_map hC
      ((isOpen_proCTopology_iff hC U.toSubgroup).mp U.isOpen')⟩
  let R (V : OpenSubgroup (proCCompletion C hC G)) : OpenSubgroup G :=
    ⟨V.toSubgroup.comap ι, V.isOpen'.preimage continuous_induced_dom⟩
  have hl (U) : R (E U) = U := OpenSubgroup.toSubgroup_injective
    (comap_closure_map_of_open hC ((isOpen_proCTopology_iff hC U.toSubgroup).mp U.isOpen'))
  refine ⟨⟨E, R, hl, fun V ↦ OpenSubgroup.toSubgroup_injective
    (closure_map_comap ι (denseRange_canonicalHom hC G) V.isOpen')⟩, ?_⟩
  intro U V
  constructor
  · intro h
    have hh : R (E U) ≤ R (E V) := fun _ hx ↦ h hx
    rwa [hl, hl] at hh
  · intro h
    exact Subgroup.topologicalClosure_mono
      (Subgroup.map_mono (show U.toSubgroup ≤ V.toSubgroup from h))

/-- The forward direction is closure of the image. -/
theorem openSubgroupEquiv_apply (U : @OpenSubgroup G _ (proCTopology hC G)) :
    letI := proCTopology hC G
    (openSubgroupEquiv hC G U).toSubgroup =
      (U.toSubgroup.map (canonicalHom hC G)).topologicalClosure := rfl

/-- The inverse direction takes the preimage under the canonical homomorphism. -/
theorem openSubgroupEquiv_symm_apply (V : OpenSubgroup (proCCompletion C hC G)) :
    letI := proCTopology hC G
    ((openSubgroupEquiv hC G).symm V).toSubgroup =
      V.toSubgroup.comap (canonicalHom hC G) := rfl

/-- **Ribes–Zalesskii, Proposition 3.2.2(b).** Normality is preserved
and reflected by the open subgroup correspondence. -/
theorem normal_closure_iff {K : Subgroup G} (hk : hC.quotients.IsOpenSubgroup K) :
    (K.map (canonicalHom hC G)).topologicalClosure.Normal ↔ K.Normal := by
  rw [← normal_comap_iff _ (denseRange_canonicalHom hC G) (isOpen_closure_map hC hk),
    comap_closure_map_of_open hC hk]

/-- **Ribes–Zalesskii, Proposition 3.2.2(d).** Closure of open subgroups
preserves relative indices. -/
theorem relIndex_closure {K L : Subgroup G} (hk : hC.quotients.IsOpenSubgroup K)
    (hl : hC.quotients.IsOpenSubgroup L) :
    (K.map (canonicalHom hC G)).topologicalClosure.relIndex
      (L.map (canonicalHom hC G)).topologicalClosure = K.relIndex L := by
  rw [← relIndex_comap _ (denseRange_canonicalHom hC G)
    (isOpen_closure_map hC hk) (isOpen_closure_map hC hl),
    comap_closure_map_of_open hC hk, comap_closure_map_of_open hC hl]

end ProCGroups.Completion
