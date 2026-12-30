/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.FreeProC.Lifting.Properties
public import Nyll.ProCGroups.FreeProC.Subdirect.QuotientWeight

/-!
# Transport of lifting properties under isomorphisms
-/

@[expose] public section

namespace ProCGroups.FreeProC.Characterization

open LocalWeight ProC

universe u

variable {G H : Type u} [Group G] [Group H] [TopologicalSpace G] [TopologicalSpace H]
    {A B : Type u} [Group A] [Group B] [TopologicalSpace A] [TopologicalSpace B]
    {α : A →ₜ* B} {E : EpimorphismClass.{u}}

/-- Proper lifting for one cover is invariant under replacing the
group by an isomorphic group. -/
theorem HasProperLifts.of_equiv (h : HasProperLifts G α) (e : G ≃ₜ* H) :
    HasProperLifts H α := by
  intro φ hφ
  let f : G →ₜ* H := ⟨e.toMulEquiv.toMonoidHom, e.continuous⟩
  let g : H →ₜ* G := ⟨e.symm.toMulEquiv.toMonoidHom, e.symm.continuous⟩
  obtain ⟨ψ, hs, hp⟩ := h (φ.comp f) (hφ.comp e.surjective)
  refine ⟨ψ.comp g, hs.comp e.symm.surjective, ContinuousMonoidHom.ext fun x ↦ ?_⟩
  exact (DFunLike.congr_fun hp (g x)).trans (congrArg φ (e.apply_symm_apply x))

/-- Strong lifting passes through a topological isomorphism. -/
theorem HasStrongLiftingProperty.of_equiv (h : HasStrongLiftingProperty G E) (e : G ≃ₜ* H) :
    HasStrongLiftingProperty H E := by
  intro A _ _ _ _ _ _ B _ _ _ _ _ _ α hα he hb ha
  rw [← localWeight_congr e] at hb ha
  exact HasProperLifts.of_equiv (h α hα he hb ha) e

/-- Isomorphic groups have the strong lifting property for exactly
the same classes of covers. -/
theorem hasStrongLiftingProperty_congr (e : G ≃ₜ* H) :
    HasStrongLiftingProperty G E ↔ HasStrongLiftingProperty H E :=
  ⟨fun h ↦ h.of_equiv e, fun h ↦ h.of_equiv e.symm⟩

end ProCGroups.FreeProC.Characterization
