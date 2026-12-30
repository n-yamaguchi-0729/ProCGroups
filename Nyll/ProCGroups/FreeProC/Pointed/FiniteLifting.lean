/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.FreeProC.Pointed.Transport
public import Nyll.ProCGroups.FreeProC.Pointed.UniversalProperty
public import Nyll.ProCGroups.ProC.InverseLimits.FiniteQuotients
public import Nyll.ProCGroups.Topologies.ContinuousMulEquiv

/-!
# A finite-target criterion for pointed freeness

Lift only pointed maps generating members of the finite group class.
The comparison from the canonical free group is then detected to be
injective on all its finite quotients.
-/

@[expose] public section

namespace ProCGroups.FreeProC.IsEpimorphicallyPointedFreeProCGroupOn

open FiniteGroupClass Generation ProC

universe u

variable {C : FiniteGroupClass.{u}} {X : Type u} [TopologicalSpace X] {x₀ : X}
    {F : Type u} [Group F] [TopologicalSpace F] [IsTopologicalGroup F]
    [CompactSpace F] [T2Space F] [TotallyDisconnectedSpace F]
    {ι : X → F} (hι : IsEpimorphicallyPointedFreeProCGroupOn (C := C) X x₀ F ι)

/-- For a continuous pointed generating map into a pro-`C` group, lifts
to finite targets in `C` suffice to establish pointed freeness. -/
theorem of_finite_lifts (hC : C.Formation) (hF : HasOpenNormalBasisInClass C F)
    (hc : Continuous ι) (hb : ι x₀ = 1) (hg : TopologicallyGenerates (Set.range ι))
    (hl : ∀ (Q : Type u) [Group Q] [TopologicalSpace Q] [DiscreteTopology Q],
      C Q → ∀ φ : X → Q, Continuous φ → φ x₀ = 1 → TopologicallyGenerates (Set.range φ) →
        ∃ f : F →ₜ* Q, ∀ x, f (ι x) = φ x) :
    IsEpimorphicallyPointedFreeProCGroupOn (C := C) X x₀ F ι := by
  let h := Space.pointedFree hC x₀
  let p := h.lift hF ι hc hb hg
  have hp : Function.Injective p := by
    apply (injective_iff_map_eq_one p).mpr
    intro a ha
    apply h.hasOpenNormalBasisInClass.eq_one_of_mem_all_openNormalSubgroupInClass
    intro U
    let q := U.quotientProj
    have hgen := topologicallyGenerates_image_of_continuousMonoidHom_surjective q
      U.quotientProj_surjective h.generates_range
    rw [← Set.range_comp] at hgen
    obtain ⟨f, hf⟩ := hl _ U.property _ (q.continuous.comp h.continuous_ι)
      ((congrArg q h.map_base).trans (map_one q)) hgen
    have he : f.comp p = q := by
      apply h.hom_ext
      intro x
      exact (congrArg f (h.lift_apply hF ι hc hb hg x)).trans (hf x)
    apply OpenNormalSubgroupInClass.quotientProj_eq_one_iff.mp
    change q a = 1
    rw [← he, ContinuousMonoidHom.comp_toFun, ha, map_one]
  let e := ContinuousMulEquiv.ofBijectiveCompactToT2 p.toMonoidHom p.continuous
    ⟨hp, h.lift_surjective hF ι hc hb hg⟩
  have he : e ∘ Space.generator hC {x₀} = ι := funext (h.lift_apply hF ι hc hb hg)
  exact he ▸ h.of_equiv hC e

end ProCGroups.FreeProC.IsEpimorphicallyPointedFreeProCGroupOn
