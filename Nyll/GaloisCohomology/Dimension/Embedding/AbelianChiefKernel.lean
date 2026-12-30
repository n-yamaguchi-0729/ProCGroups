/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.GaloisCohomology.Dimension.Embedding.ElementaryKernels
public import Nyll.ProCGroups.LocalWeight.ChiefSteps

/-!
# Finite abelian minimal normal p-subgroups

The elements killed by p form a normal subgroup of the ambient group.
If it were trivial then all elements of p-power order would vanish by
induction. Minimality therefore gives exponent dividing p.
-/

@[expose] public section

namespace ContinuousCohomology

open ProCGroups.LocalWeight
open scoped IsMulCommutative

variable {E : Type*} [Group E] {K : Subgroup E} [K.Normal] [IsMulCommutative K]
  {p : ℕ}

/-- A finite abelian p-group minimal among the nontrivial normal
subgroups of its ambient group is elementary abelian. -/
theorem IsFiniteElementaryAbelian.of_chief [Finite K] (hK : IsPGroup p K)
    (h : IsChiefStep K ⊥) : IsFiniteElementaryAbelian p K := by
  let L : Subgroup E :=
    { carrier := {x : E | x ∈ K ∧ x ^ p = 1}
      one_mem' := ⟨K.one_mem, one_pow _⟩
      mul_mem' := by
        intro a b ha hb
        have hc : Commute a b :=
          congrArg Subtype.val (mul_comm (⟨a, ha.1⟩ : K) ⟨b, hb.1⟩)
        exact ⟨K.mul_mem ha.1 hb.1, by rw [hc.mul_pow, ha.2, hb.2, one_mul]⟩
      inv_mem' := by
        intro a ha
        exact ⟨K.inv_mem ha.1, by rw [inv_pow, ha.2, inv_one]⟩ }
  have hn : L.Normal := by
    refine ⟨fun x hx g ↦ ⟨Subgroup.Normal.conj_mem (H := K) x hx.1 g, ?_⟩⟩
    rw [conj_pow, hx.2, mul_one, mul_inv_cancel]
  have hl : L ≤ K := fun _ hx ↦ hx.1
  have he : L = K := by
    by_contra hne
    have hbot := h.2.2 L hn bot_le (lt_of_le_of_ne hl hne)
    apply h.2.1.not_ge
    intro x hx
    obtain ⟨n, hh⟩ := hK (⟨x, hx⟩ : K)
    have hv : x ^ p ^ n = 1 := congrArg Subtype.val hh
    apply Subgroup.mem_bot.mpr
    clear hh
    induction n with
    | zero => simpa only [pow_zero, pow_one] using hv
    | succ n ih =>
      rw [pow_succ, pow_mul] at hv
      have hmem : x ^ p ^ n ∈ L := ⟨K.pow_mem hx _, hv⟩
      rw [hbot] at hmem
      exact ih (Subgroup.mem_bot.mp hmem)
  refine ⟨inferInstance, inferInstance, fun x ↦ ?_⟩
  have hx : x.val ∈ L := he.symm ▸ x.property
  exact Subtype.ext hx.2

end ContinuousCohomology
