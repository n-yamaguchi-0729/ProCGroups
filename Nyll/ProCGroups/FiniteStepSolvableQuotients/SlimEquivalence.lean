/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.FiniteStepSolvableQuotients.SlimnessAndTorsion

/-! # Transport of slimness by a continuous group isomorphism -/

@[expose] public section

namespace AbFaithfulness

open ProCGroups.FiniteStepSolvableQuotients

universe u v

/-- Slimness is preserved by a continuous group isomorphism. -/
theorem isSlim_of_continuousMulEquiv
    {G : Type u} {H : Type v} [Group G] [Group H]
    [TopologicalSpace G] [TopologicalSpace H]
    (e : G ≃ₜ* H) (hG : IsSlim G) : IsSlim H := by
  intro U
  apply (Subgroup.eq_bot_iff_forall _).mpr
  intro z hz
  let V : OpenSubgroup G := U.comap e.toMonoidHom e.continuous
  have hcent : e.symm z ∈ Subgroup.centralizer (V : Set G) := by
    intro y hy
    apply e.injective
    simpa only [map_mul, e.apply_symm_apply] using hz (e y) hy
  have hone : e.symm z = 1 := Subgroup.mem_bot.mp ((hG V) ▸ hcent)
  exact e.symm.injective (hone.trans e.symm.map_one.symm)

end AbFaithfulness
