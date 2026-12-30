/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.FiniteGroups.FrobeniusNormObstruction
public import Nyll.ProCGroups.FiniteGroups.FrobeniusAbelianAction
public import Nyll.ProCGroups.Profinite.FrobeniusNormalSubgroups

/-!
# Uniqueness of a Frobenius kernel

Two kernels are comparable. Strict inclusion would exhibit a Frobenius
group as a subgroup of a Frobenius complement, contradicting the norm
identity on the center of a Sylow subgroup.
-/

@[expose] public section

namespace ProCGroups

open _root_.Subgroup

variable {G T : Type*} [Group G] [Group T] [Finite G] {H L K R : Subgroup G}

/-- A Frobenius complement cannot contain a Frobenius group. -/
theorem IsIsolatedSubgroup.not_contains_frobenius (h : IsIsolatedSubgroup H)
    (f : T →* H) (hf : Function.Injective f) {A : Subgroup T}
    (ha : IsIsolatedSubgroup A) : False := by
  have : Finite T := Finite.of_injective f hf
  obtain ⟨B, _, _, _, hc, ρ, hρ⟩ := h.exists_coprime_abelian_action
  obtain ⟨x, hx⟩ := exists_ne (1 : B)
  have hp := FiniteGroups.pow_card_kernel_eq_one (ρ.comp f) ha
    (fun g hg ↦ hρ (f g) (fun he ↦ hg (hf (he.trans (map_one f).symm)))) x
  have hd := (orderOf_dvd_of_pow_eq_one hp).trans
    (ha.kernel.card_subgroup_dvd_card.trans (card_dvd_of_injective f hf))
  exact hx (orderOf_eq_one_iff.mp (Nat.eq_one_of_dvd_coprimes hc hd
    (orderOf_dvd_natCard x)))

namespace IsFiniteFrobeniusKernel

private theorem not_lt (hk : IsFiniteFrobeniusKernel K) (hr : IsFiniteFrobeniusKernel R)
    (hlt : K < R) : False := by
  have := hk.normal
  obtain ⟨H, hc, hi⟩ := hk.exists_isolated_complement
  obtain ⟨L, _, hl⟩ := (hr.quotient_of_lt hlt).exists_isolated_complement
  exact hi.not_contains_frobenius hc.symm.QuotientMulEquiv.toMonoidHom
    hc.symm.QuotientMulEquiv.injective hl

/-- **Ribes–Zalesskii, Theorem 4.6.1(b).** A finite Frobenius group
has just one Frobenius kernel. -/
theorem eq (hk : IsFiniteFrobeniusKernel K) (hr : IsFiniteFrobeniusKernel R) : K = R := by
  have := hk.normal
  rcases hr.normal_le_or_ge (N := K) with h | h
  · exact h.eq_or_lt.resolve_right (hk.not_lt hr)
  · exact (h.eq_or_lt.resolve_right (hr.not_lt hk)).symm

end IsFiniteFrobeniusKernel

/-- The kernel construction is independent of the isolated subgroup. -/
theorem IsIsolatedSubgroup.kernel_eq (h : IsIsolatedSubgroup H)
    (hl : IsIsolatedSubgroup L) : h.kernel = hl.kernel :=
  h.isFiniteFrobeniusKernel.eq hl.isFiniteFrobeniusKernel

end ProCGroups
