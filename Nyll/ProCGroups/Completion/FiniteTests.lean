/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.Completion.Closure
public import Nyll.ProCGroups.Completion.CompletedImage
public import Nyll.ProCGroups.Completion.Injectivity

/-!
# Testing maps on completions using finite quotients

Injectivity corresponds to cofinality of pulled-back kernels.
Surjectivity is detected separately on each finite quotient.
-/

@[expose] public section

namespace ProCGroups.Completion

open FiniteGroupClass Topology

universe u

variable {C : FiniteGroupClass.{u}} (hC : C.Formation) {G H : Type u} [Group G] [Group H]
    (f : G →* H) (hf : @Continuous G H (proCTopology hC G) (proCTopology hC H) f)

/-- The finite kernel criterion for injectivity of a completed map. -/
theorem injective_completionMap_iff_cofinal :
    Function.Injective (completionMap hC f hf) ↔
      ∀ K : Subgroup G, hC.quotients.contains K →
        ∃ N : Subgroup H, hC.quotients.contains N ∧ N.comap f ≤ K := by
  let := proCTopology hC G
  let := proCTopology hC H
  have := proCTopology_isTopologicalGroup hC G
  have := proCTopology_isTopologicalGroup hC H
  rw [injective_completionMap_iff, IsTopologicalGroup.isInducing_iff_nhds_one]
  have hle : 𝓝 (1 : G) ≤ Filter.comap f (𝓝 (1 : H)) := by
    rw [← Filter.tendsto_iff_comap, ← map_one f]
    exact hf.continuousAt
  rw [le_antisymm_iff, and_iff_right hle, (proCTopology_basis hC G).ge_iff]
  exact forall_congr' fun K ↦ forall_congr' fun _ ↦
    ((proCTopology_basis hC H).comap f).mem_iff

/-- Density of an abstract homomorphism for the full pro-\(C\)
topology is equivalent to surjectivity on each admissible quotient. -/
theorem denseRange_iff_finite_quotients :
    @DenseRange H (proCTopology hC H) G f ↔
      ∀ (N : Subgroup H) [N.Normal], C (H ⧸ N) →
        Function.Surjective ((QuotientGroup.mk' N).comp f) := by
  let := proCTopology hC H
  have := proCTopology_isTopologicalGroup hC H
  constructor
  · intro hd N _ hn y
    obtain ⟨z, rfl⟩ := QuotientGroup.mk'_surjective N y
    have ho := (isOpen_proCTopology_iff hC N).mpr ⟨N, ⟨inferInstance, hn⟩, le_rfl⟩
    obtain ⟨x, hx⟩ := hd.exists_mem_open (ho.preimage (continuous_inv.mul
      (continuous_const (y := z)))) ⟨z, by
        change z⁻¹ * z ∈ N
        rw [inv_mul_cancel]
        exact N.one_mem⟩
    exact ⟨x, QuotientGroup.eq.mpr hx⟩
  · intro h z
    change z ∈ closure (f.range : Set H)
    rw [closure_proCTopology]
    apply Subgroup.mem_sInf.mpr
    rintro K ⟨⟨N, ⟨_, hn⟩, hnk⟩, hfK⟩
    obtain ⟨x, hx⟩ := h N hn (QuotientGroup.mk' N z)
    have hx' : (f x)⁻¹ * z ∈ N := QuotientGroup.eq.mp hx
    simpa only [mul_inv_cancel_left] using K.mul_mem (hfK ⟨x, rfl⟩) (hnk hx')

/-- A map on completions is surjective if and only if the abstract
map has dense image in the full pro-\(C\) topology of the target. -/
theorem surjective_completionMap_iff_denseRange :
    Function.Surjective (completionMap hC f hf) ↔ @DenseRange H (proCTopology hC H) G f := by
  let := proCTopology hC H
  change Function.Surjective (completionMap hC f hf).toMonoidHom ↔ _
  rw [← MonoidHom.range_eq_top, range_completionMap]
  constructor
  · intro he z
    change z ∈ closure (f.range : Set H)
    rw [closure_proCTopology, ← comap_closure_map, he]
    exact Subgroup.mem_top _
  · intro hd
    have h := (denseRange_canonicalHom hC H).comp hd continuous_induced_dom
    rw [← MonoidHom.range_comp]
    exact top_unique fun y _ ↦ h y

end ProCGroups.Completion
