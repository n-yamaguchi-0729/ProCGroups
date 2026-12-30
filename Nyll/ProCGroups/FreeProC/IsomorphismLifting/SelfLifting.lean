/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.FreeProC.Subdirect.LiftingStep

/-!
# Proper lifting of the identity
-/

@[expose] public section

namespace ProCGroups.FreeProC.Characterization

universe u

variable {A G : Type u} [Group A] [Group G] [TopologicalSpace A] [TopologicalSpace G]
    {α : A →ₜ* G}

/-- A proper lift of the identity forces the covering map to be
bijective. -/
theorem HasProperLifts.bijective (h : HasProperLifts G α) : Function.Bijective α := by
  obtain ⟨ψ, hs, he⟩ := h (ContinuousMonoidHom.id G) Function.surjective_id
  have hr : Function.RightInverse ψ α := fun g ↦ DFunLike.congr_fun he g
  exact ⟨hr.leftInverse_of_surjective hs |>.injective, hr.surjective⟩

variable [CompactSpace A] [T2Space G]

/-- A cover admitting proper lifts from its own target is a
topological isomorphism. -/
noncomputable def HasProperLifts.equiv (h : HasProperLifts G α) : A ≃ₜ* G :=
  ContinuousMulEquiv.ofBijectiveCompactToT2 α.toMonoidHom α.continuous h.bijective

/-- The isomorphism is the original covering homomorphism. -/
@[simp] theorem HasProperLifts.equiv_apply (h : HasProperLifts G α) (a : A) :
    h.equiv a = α a := rfl

/-- Proper lifting from the target characterizes the bijective covers. -/
theorem hasProperLifts_self_iff : HasProperLifts G α ↔ Function.Bijective α := by
  refine ⟨fun h ↦ h.bijective, fun h φ hφ ↦ ?_⟩
  let e := ContinuousMulEquiv.ofBijectiveCompactToT2 α.toMonoidHom α.continuous h
  let f : G →ₜ* A := ⟨e.symm.toMulEquiv.toMonoidHom, e.symm.continuous⟩
  exact ⟨f.comp φ, e.symm.surjective.comp hφ, ContinuousMonoidHom.ext fun g ↦
    e.apply_symm_apply (φ g)⟩

end ProCGroups.FreeProC.Characterization
