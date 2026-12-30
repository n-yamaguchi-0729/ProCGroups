/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.FreeProC.Subdirect.LiftingStep
public import Nyll.ProCGroups.LocalWeight.ChiefSteps

/-!
# The kernel of a transition between nested quotients
-/

@[expose] public section

namespace ProCGroups.FreeProC.Characterization

open LocalWeight

universe u

variable {H : Type u} [Group H] [TopologicalSpace H] {M N : Subgroup H} [M.Normal] [N.Normal]
    (hle : M ≤ N)

/-- The subgroup in the original group lying over the transition kernel. -/
theorem comap_ker_quotientStep :
    (quotientStep hle).toMonoidHom.ker.comap (QuotientGroup.mk' M) = N := by
  ext x
  exact QuotientGroup.eq_one_iff x

/-- The canonical epimorphism from the larger subgroup to the
transition kernel. -/
def quotientStepKerProjection : N →ₜ* (quotientStep hle).toMonoidHom.ker where
  toMonoidHom := ((QuotientGroup.mk' M).comp N.subtype).codRestrict
    (quotientStep hle).toMonoidHom.ker (fun x ↦ (QuotientGroup.eq_one_iff x.val).mpr x.property)
  continuous_toFun := (QuotientGroup.continuous_mk.comp continuous_subtypeVal).subtype_mk _

/-- The projection realizes every element of the transition kernel. -/
theorem quotientStepKerProjection_surjective :
    Function.Surjective (quotientStepKerProjection hle) := by
  rintro ⟨z, hz⟩
  obtain ⟨x, rfl⟩ := QuotientGroup.mk'_surjective M z
  exact ⟨⟨x, (QuotientGroup.eq_one_iff x).mp hz⟩, rfl⟩

/-- The projection to the transition kernel kills precisely the smaller subgroup. -/
theorem ker_quotientStepKerProjection :
    (quotientStepKerProjection hle).toMonoidHom.ker = M.subgroupOf N := by
  ext x
  change quotientStepKerProjection hle x = 1 ↔ x.val ∈ M
  rw [← Subtype.val_inj]
  exact QuotientGroup.eq_one_iff x.val

/-- The transition kernel is isomorphic to the relative quotient. -/
noncomputable def quotientStepKerEquiv :
    N ⧸ M.subgroupOf N ≃* (quotientStep hle).toMonoidHom.ker :=
  (QuotientGroup.quotientMulEquivOfEq (ker_quotientStepKerProjection hle).symm).trans
    (QuotientGroup.quotientKerEquivOfSurjective (quotientStepKerProjection hle).toMonoidHom
      (quotientStepKerProjection_surjective hle))

/-- For a chief step the transition kernel is minimal normal in the
finer quotient. -/
theorem isChiefStep_ker_quotientStep (hs : IsChiefStep N M) :
    IsChiefStep (quotientStep hle).toMonoidHom.ker ⊥ := by
  let q := QuotientGroup.mk' M
  have hq := QuotientGroup.mk'_surjective M
  have hb : (⊥ : Subgroup (H ⧸ M)).comap q = M := QuotientGroup.ker_mk' M
  have ht := Subgroup.comap_lt_comap_of_surjective hq
    (K := ⊥) (L := (quotientStep hle).toMonoidHom.ker)
  refine ⟨inferInstance, ht.mp ?_, ?_⟩
  · rw [comap_ker_quotientStep, show (⊥ : Subgroup (H ⧸ M)).comap (QuotientGroup.mk' M) = M
      from hb]
    exact hs.2.1
  · intro L hl _ hh
    have hlt := (Subgroup.comap_lt_comap_of_surjective hq).mpr hh
    rw [comap_ker_quotientStep] at hlt
    have hle' : M ≤ L.comap q := hb.ge.trans (Subgroup.comap_mono bot_le)
    exact Subgroup.comap_injective hq ((hs.2.2 (L.comap q) inferInstance hle' hlt).trans hb.symm)

end ProCGroups.FreeProC.Characterization
