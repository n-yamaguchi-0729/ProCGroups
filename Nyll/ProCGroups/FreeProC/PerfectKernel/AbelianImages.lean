/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.FreeProC.ResidualQuotients.Characteristic
public import Nyll.ProCGroups.FiniteGroups.StandardClasses

/-!
# Detecting abelian images by the closed commutator
-/

@[expose] public section

open scoped commutatorElement

namespace ProCGroups

universe u v

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {H : Type v} [Group H] [TopologicalSpace H] [T2Space H]

/-- A continuous homomorphism has commuting image exactly when
it kills the closed commutator. -/
theorem closedCommutator_le_ker_iff (f : G →ₜ* H) :
    Subgroup.closedCommutator G ≤ f.toMonoidHom.ker ↔
      ∀ x y : G, f x * f y = f y * f x := by
  constructor
  · intro h x y
    rw [← commutatorElement_eq_one_iff_mul_comm, ← map_commutatorElement]
    exact h (Subgroup.commutator_le_closedCommutator G
      (Subgroup.commutator_mem_commutator (Subgroup.mem_top x) (Subgroup.mem_top y)))
  · intro h
    refine Subgroup.topologicalClosure_minimal _ ?_ (ContinuousMonoidHom.isClosed_ker f)
    apply Subgroup.commutator_le.mpr
    intro x _ y _
    change f ⁅x, y⁆ = 1
    rw [map_commutatorElement, commutatorElement_eq_one_iff_mul_comm]
    exact h x y

/-- The image of a subgroup in a finite quotient is abelian exactly
when the quotient map kills its closed commutator. -/
theorem closedCommutator_map_subtype_le_ker_iff [Finite H] (K : Subgroup G) (f : G →ₜ* H) :
    (Subgroup.closedCommutator K).map K.subtype ≤ f.toMonoidHom.ker ↔
      FiniteGroupClass.abelian (K.map f.toMonoidHom) := by
  let g : K →ₜ* H := f.comp ⟨K.subtype, continuous_subtypeVal⟩
  rw [Subgroup.map_le_iff_le_comap]
  change Subgroup.closedCommutator K ≤ g.toMonoidHom.ker ↔ _
  rw [closedCommutator_le_ker_iff]
  constructor
  · intro h
    refine ⟨inferInstance, ?_⟩
    rintro ⟨_, x, hx, rfl⟩ ⟨_, y, hy, rfl⟩
    exact Subtype.ext (h ⟨x, hx⟩ ⟨y, hy⟩)
  · intro h x y
    exact congrArg Subtype.val (h.2 ⟨f x, x, x.property, rfl⟩ ⟨f y, y, y.property, rfl⟩)

/-- A topologically perfect subgroup has no nontrivial finite abelian
image, even if the entire ambient quotient is nonabelian. -/
theorem map_eq_bot_of_perfect_of_abelian [Finite H] (K : Subgroup G)
    (hp : Subgroup.closedCommutator K = ⊤) (f : G →ₜ* H)
    (ha : FiniteGroupClass.abelian (K.map f.toMonoidHom)) : K.map f.toMonoidHom = ⊥ := by
  have h := (closedCommutator_map_subtype_le_ker_iff K f).mpr ha
  rw [hp] at h
  apply le_bot_iff.mp
  rintro _ ⟨x, hx, rfl⟩
  exact h ⟨⟨x, hx⟩, Subgroup.mem_top _, rfl⟩

end ProCGroups
