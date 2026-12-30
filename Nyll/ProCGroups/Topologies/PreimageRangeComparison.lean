/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.Topologies.ContinuousMulEquiv
public import Mathlib.Algebra.Group.Subgroup.Map

/-! # Continuous comparison with the preimage of a range -/

@[expose] public section

noncomputable section

namespace ProCGroups

/-- An injective map over a commutative square gives the preimage of the base
range if it contains the target kernel and the source projection is surjective. -/
def continuousMulEquiv_preimage_range_of_ker_le
    {P Q A B : Type*} [Group P] [Group Q] [Group A] [Group B]
    [TopologicalSpace P] [TopologicalSpace Q] [CompactSpace P] [T2Space Q]
    (f : P →ₜ* Q) (p : P →* A) (q : Q →* B) (r : A →* B)
    (hf : Function.Injective f) (hp : Function.Surjective p)
    (hker : q.ker ≤ f.toMonoidHom.range) (hcomm : ∀ x, q (f x) = r (p x)) :
    P ≃ₜ* r.range.comap q := by
  have hmem (x : P) : f x ∈ r.range.comap q := ⟨p x, (hcomm x).symm⟩
  apply ContinuousMulEquiv.ofBijectiveCompactToT2
    (f.toMonoidHom.codRestrict (r.range.comap q) hmem) (f.continuous.subtype_mk hmem)
  constructor
  · intro x y hxy
    exact hf (congrArg Subtype.val hxy)
  · intro y
    obtain ⟨a, ha⟩ : ∃ a : A, r a = q y.val := y.property
    obtain ⟨x, hx⟩ := hp a
    have hd : y.val * (f x)⁻¹ ∈ q.ker := by
      change q (y.val * (f x)⁻¹) = 1
      rw [map_mul, map_inv, hcomm x, hx, ha, mul_inv_cancel]
    obtain ⟨z, hz⟩ := hker hd
    refine ⟨z * x, Subtype.ext ?_⟩
    change f (z * x) = y.val
    have hz' : f z = y.val * (f x)⁻¹ := hz
    rw [map_mul, hz', inv_mul_cancel_right]

/-- The equivalence acts by the original map into the target. -/
theorem continuousMulEquiv_preimage_range_of_ker_le_val
    {P Q A B : Type*} [Group P] [Group Q] [Group A] [Group B]
    [TopologicalSpace P] [TopologicalSpace Q] [CompactSpace P] [T2Space Q]
    (f : P →ₜ* Q) (p : P →* A) (q : Q →* B) (r : A →* B)
    (hf : Function.Injective f) (hp : Function.Surjective p)
    (hker : q.ker ≤ f.toMonoidHom.range) (hcomm : ∀ x, q (f x) = r (p x)) (x : P) :
    (continuousMulEquiv_preimage_range_of_ker_le f p q r hf hp hker hcomm x).val = f x := rfl

end ProCGroups
