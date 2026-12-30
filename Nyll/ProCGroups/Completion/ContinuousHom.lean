/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.Completion.ProCTopology

/-!
# Homomorphisms for the full pro-C topology

A homomorphism is continuous precisely when its composites with the
admissible finite quotient maps have image in the formation.
-/

@[expose] public section

namespace ProCGroups.Completion

open FiniteGroupClass ProC

universe u

variable {C : FiniteGroupClass.{u}} (hC : C.Formation) {G H : Type u} [Group G] [Group H]

/-- A test for continuity of abstract homomorphisms in terms of
admissible quotient kernels. -/
theorem continuous_iff_comap (f : G →* H) :
    @Continuous G H (proCTopology hC G) (proCTopology hC H) f ↔
      ∀ N : Subgroup H, hC.quotients.contains N → hC.quotients.IsOpenSubgroup (N.comap f) := by
  let := proCTopology hC G
  let := proCTopology hC H
  have := proCTopology_isTopologicalGroup hC G
  have := proCTopology_isTopologicalGroup hC H
  constructor
  · intro hf N hn
    exact (isOpen_proCTopology_iff hC _).mp
      (((isOpen_proCTopology_iff hC N).mpr ⟨N, hn, le_rfl⟩).preimage hf)
  · intro h
    apply continuous_of_continuousAt_one f
    rw [ContinuousAt, map_one]
    exact (proCTopology_basis hC H).tendsto_right_iff.mpr fun N hn ↦
      (proCTopology_basis hC G).mem_iff.mpr (h N hn)

/-- The continuity condition expressed entirely in terms of the images
of the homomorphism in the finite quotients of its codomain. -/
theorem continuous_iff_range (f : G →* H) :
    @Continuous G H (proCTopology hC G) (proCTopology hC H) f ↔
      ∀ (N : Subgroup H) [N.Normal], C (H ⧸ N) → C ((QuotientGroup.mk' N).comp f).range := by
  rw [continuous_iff_comap hC]
  have he (N : Subgroup H) [N.Normal] :
      ((QuotientGroup.mk' N).comp f).ker = N.comap f := by
    ext x
    exact QuotientGroup.eq_one_iff (f x)
  constructor
  · intro h N _ hn
    rw [← hC.contains_ker_iff, he]
    obtain ⟨K, hk, hkn⟩ := h N ⟨inferInstance, hn⟩
    exact hC.quotients.upward_closed hk hkn inferInstance
  · rintro h N ⟨_, hn⟩
    rw [← he]
    exact ⟨_, (hC.contains_ker_iff _).mpr (h N hn), le_rfl⟩

/-- For every formation an epimorphism is continuous in the full
pro-\(C\) topologies. -/
theorem continuous_of_surjective {f : G →* H} (hf : Function.Surjective f) :
    @Continuous G H (proCTopology hC G) (proCTopology hC H) f := by
  rw [continuous_iff_comap hC]
  rintro N ⟨_, hn⟩
  let g := (QuotientGroup.mk' N).comp f
  have hs : Function.Surjective g := (QuotientGroup.mk'_surjective N).comp hf
  refine ⟨g.ker, ⟨inferInstance, C.mem_of_mulEquiv
    (QuotientGroup.quotientKerEquivOfSurjective g hs).symm hn⟩, ?_⟩
  exact fun x hx ↦ (QuotientGroup.eq_one_iff (f x)).mp hx

/-- A map with normal image is continuous when the formation is closed
under taking normal subgroups. -/
theorem continuous_of_normal_range (hN : C.NormalSubgroupClosed)
    {f : G →* H} (hf : f.range.Normal) :
    @Continuous G H (proCTopology hC G) (proCTopology hC H) f := by
  rw [continuous_iff_range hC]
  intro N _ hn
  rw [MonoidHom.range_comp]
  have := hf.map _ (QuotientGroup.mk'_surjective N)
  exact hN _ hn

/-- Over a variety all abstract group homomorphisms are continuous in
the full pro-\(C\) topologies. -/
theorem continuous_of_variety (hV : C.Variety) (f : G →* H) :
    @Continuous G H (proCTopology hC G) (proCTopology hC H) f :=
  (continuous_iff_range hC f).mpr fun _ _ hn ↦ hV.subgroupClosed _ hn

end ProCGroups.Completion
