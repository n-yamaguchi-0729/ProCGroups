/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.CompletedGroupAlgebra.ProfiniteModules.Projective.CofreeInjectivity

/-!
# Enough injectives and the direct factor criterion

Taking characters of a continuous linear surjection onto the dual gives a
monomorphism into a cofree module. It splits when the original module is
injective (Ribes–Zalesskii, Proposition 5.4.4(b,c)).
-/

@[expose] public section

noncomputable section

namespace CompletedGroupAlgebra

universe u v w z

variable {R : Type u} [Ring R] [TopologicalSpace R] [IsTopologicalRing R] [CompactSpace R]
variable {M : Type v} [AddCommGroup M] [Module R M] [TopologicalSpace M]
  [DiscreteTopology M] [ContinuousSMul R M]

variable (R M)

/-- Embed a discrete module in the character module of a power of the
opposite ring. -/
theorem exists_dual_product_embedding :
    ∃ S : Set (ModuleDual M), ∃ i : M →L[R] OppositeDual (S → Rᵐᵒᵖ),
      Function.Injective i := by
  have := ModuleDual.totallyDisconnectedSpace R M
  obtain ⟨S, p, hp, _⟩ := FreeModule.exists_product_surjection Rᵐᵒᵖ (ModuleDual M)
  let e := OppositeDual.leftDiscreteEquiv R M
  have hi : Function.Injective (OppositeDual.map p) :=
    (ModuleDual.profinite_map_injective_iff p).mpr hp
  exact ⟨S, (OppositeDual.map p).comp e.toContinuousLinearMap, hi.comp e.injective⟩

variable [TotallyDisconnectedSpace R]

/-- The category of discrete modules over a profinite ring has enough
injectives, with explicit cofree targets. -/
theorem enough_discreteInjectives :
    ∃ S : Set (ModuleDual M), DiscreteInjective.{w} R (OppositeDual (S → Rᵐᵒᵖ)) ∧
      ∃ i : M →L[R] OppositeDual (S → Rᵐᵒᵖ), Function.Injective i := by
  obtain ⟨S, i, hi⟩ := exists_dual_product_embedding R M
  exact ⟨S, discreteInjective_dual_product R S, i, hi⟩

variable {R M}

/-- A discrete module is injective precisely when it is a direct factor of
the character module of a power of the opposite ring. -/
theorem discreteInjective_iff_factor_dual_product :
    DiscreteInjective.{w} R M ↔
      ∃ S : Set (ModuleDual M), IsModuleFactor R M (OppositeDual (S → Rᵐᵒᵖ)) := by
  constructor
  · intro h
    obtain ⟨S, i, hi⟩ := exists_dual_product_embedding R M
    exact ⟨S, h.isModuleFactor i hi⟩
  · rintro ⟨S, hs⟩
    exact hs.injective (discreteInjective_dual_product R S)

/-- The injective discrete modules are precisely the direct factors of
cofree discrete modules. -/
theorem discreteInjective_iff_factor_cofree :
    DiscreteInjective.{w} R M ↔
    ∃ N : Type (max u v), ∃ _ : AddCommGroup N, ∃ _ : Module R N, ∃ _ : TopologicalSpace N,
      ∃ _ : IsTopologicalAddGroup N, ∃ _ : ContinuousSMul R N, ∃ _ : DiscreteTopology N,
        DiscreteCofree.{v, z} R N ∧ IsModuleFactor R M N := by
  constructor
  · intro h
    obtain ⟨S, hs⟩ := discreteInjective_iff_factor_dual_product.mp h
    exact ⟨OppositeDual (S → Rᵐᵒᵖ), inferInstance, inferInstance, inferInstance, inferInstance,
      inferInstance, inferInstance, discreteCofree_dual_product R S, hs⟩
  · rintro ⟨N, _, _, _, _, _, _, hn, hs⟩
    exact hs.injective hn.injective

end CompletedGroupAlgebra
