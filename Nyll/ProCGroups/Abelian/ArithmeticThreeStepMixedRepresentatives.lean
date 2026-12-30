/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.Abelian.ArithmeticThreeStepCongr

/-! # The original representatives under reduction through the three-step quotient -/

public section

noncomputable section

namespace ProCGroups.Abelian.MixedAbelianProSigma

universe u v

variable {P Q : Type u} {Γ : Type v}
  [Group P] [TopologicalSpace P] [IsTopologicalGroup P] [CompactSpace P] [T2Space P]
  [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] [CompactSpace Q] [T2Space Q]
  [Group Γ] [TopologicalSpace Γ] [T2Space Γ]
  (sigma : Set ℕ) (p : P →ₜ* Γ) (q : Q →ₜ* Γ)
  (e : P ≃ₜ* Q) (he : ∀ z, q (e z) = p z)

/-- The mixed comparison sends each original representative to its image
under the given full-group isomorphism, also when computed via three steps. -/
theorem mixedEquivOfThreeStep_arithmeticThreeStepCongr_apply_mk (z : P) :
    mixedEquivOfThreeStep sigma p q (arithmeticThreeStepCongr p q e he)
        (arithmeticThreeStepCongr_over_base p q e he)
        (arithmeticMk sigma p.toMonoidHom.ker z) = arithmeticMk sigma q.toMonoidHom.ker (e z) := by
  let Q := arithmeticThreeStepMixedEquiv sigma q
  apply Q.injective
  exact Q.apply_symm_apply _

end ProCGroups.Abelian.MixedAbelianProSigma
