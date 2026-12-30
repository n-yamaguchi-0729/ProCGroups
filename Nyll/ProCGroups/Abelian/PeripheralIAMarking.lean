/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.Abelian.TopologicalAbelianization
public import Mathlib.GroupTheory.QuotientGroup.Basic

/-! # Transport of peripheral IA rigidity along a group equivalence -/

@[expose] public section

noncomputable section

open ProCGroups ProCGroups.Abelian

namespace ProCGroups

/-- Conjugating a peripheral IA automorphism along a peripheral marking preserves the
property of being inner. -/
theorem exists_peripheralIA_conjugation_of_marking
    {M N : Type*} [Group M] [Group N] [TopologicalSpace M] [TopologicalSpace N]
    [IsTopologicalGroup M] [IsTopologicalGroup N]
    (I : Subgroup M) (J : Subgroup N) (m : M ≃ₜ* N)
    (hm : I.map m.toMulEquiv.toMonoidHom = J)
    (hIA : ∀ d : M ≃ₜ* M, I.map d.toMulEquiv.toMonoidHom = I →
      (∀ x, TopologicalAbelianization.mk _ (d x) = TopologicalAbelianization.mk _ x) →
      ∃ c : M, ∀ x, d x = c * x * c⁻¹)
    (d : N ≃ₜ* N) (hd : J.map d.toMulEquiv.toMonoidHom = J)
    (hAb : ∀ x, TopologicalAbelianization.mk _ (d x) = TopologicalAbelianization.mk _ x) :
    ∃ c : N, ∀ x, d x = c * x * c⁻¹ := by
  let f := (m.trans d).trans m.symm
  have hm' : J.map m.symm.toMulEquiv.toMonoidHom = I :=
    (Subgroup.map_symm_eq_iff_map_eq I (e := m.toMulEquiv)).mpr hm
  have hf : I.map f.toMulEquiv.toMonoidHom = I := by
    change I.map (m.symm.toMulEquiv.toMonoidHom.comp
      (d.toMulEquiv.toMonoidHom.comp m.toMulEquiv.toMonoidHom)) = _
    rw [← Subgroup.map_map, ← Subgroup.map_map, hm, hd, hm']
  have hfAb (x : M) : TopologicalAbelianization.mk _ (f x) = TopologicalAbelianization.mk _ x := by
    have he := congrArg (TopologicalAbelianization.congr m.symm) (hAb (m x))
    rw [TopologicalAbelianization.congr_apply_mk, TopologicalAbelianization.congr_apply_mk,
      m.symm_apply_apply] at he
    exact he
  obtain ⟨c, hc⟩ := hIA f hf hfAb
  refine ⟨m c, fun x => ?_⟩
  have he := congrArg m (hc (m.symm x))
  change m (m.symm (d (m (m.symm x)))) = m (c * m.symm x * c⁻¹) at he
  rwa [m.apply_symm_apply, m.apply_symm_apply, map_mul, map_mul, map_inv, m.apply_symm_apply] at he

end ProCGroups
