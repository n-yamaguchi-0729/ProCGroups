/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.GroupTheory.Complement
public import Mathlib.GroupTheory.IndexNormal

/-!
# Computing the normal core using representatives

In the convention of Ribes–Zalesskii, §2.1, the conjugate by g is
the preimage under conjugation by g. Representatives of the right
cosets suffice to compute their intersection.
-/

@[expose] public section

namespace ProCGroups

universe u

variable {G : Type u} [Group G] (H : Subgroup G)

/-- It suffices to intersect over any set meeting every right coset. -/
theorem normalCore_eq_iInf_of_rightCosets {T : Set G}
    (hT : ∀ g : G, ∃ h : H, (h : G) * g ∈ T) :
    H.normalCore = ⨅ t : T, H.comap (MulAut.conj (t : G)) := by
  ext x
  rw [Subgroup.mem_iInf]
  constructor
  · exact fun hx t ↦ hx t.val
  · intro hx g
    obtain ⟨h, hh⟩ := hT g
    have ha : ((h : G) * g) * x * ((h : G) * g)⁻¹ ∈ H := hx ⟨_, hh⟩
    rw [mul_inv_rev, mul_assoc, mul_assoc, H.mul_mem_cancel_left h.property,
      ← mul_assoc x, ← mul_assoc g, H.mul_mem_cancel_right (H.inv_mem h.property)] at ha
    simpa only [mul_assoc] using ha

/-- The normal core is the intersection over a right transversal,
which is finite for finite-index subgroups. -/
theorem normalCore_eq_iInf_rightTransversal (T : H.RightTransversal) :
    H.normalCore = ⨅ t : T.val, H.comap (MulAut.conj (t : G)) :=
  normalCore_eq_iInf_of_rightCosets H fun g ↦
    (T.property.existsUnique_mul_mem_right g).exists

/-- For finite index, the intersection has a set of representatives
whose cardinality is exactly the index. -/
theorem exists_finset_normalCore [H.FiniteIndex] :
    ∃ t : Finset G, t.card = H.index ∧
      H.normalCore = ⨅ x ∈ t, H.comap (MulAut.conj x) := by
  let T : H.RightTransversal := default
  have hfin := T.property.finite_right
  refine ⟨hfin.toFinset, ?_, ?_⟩
  · rw [← Set.ncard_eq_toFinset_card T.val hfin, T.property.ncard_right]
  · rw [normalCore_eq_iInf_rightTransversal H T, iInf_subtype]
    simp only [Set.Finite.mem_toFinset]

end ProCGroups
