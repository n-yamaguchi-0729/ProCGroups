/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.FiniteGroups.FrobeniusKernel
public import Nyll.ProCGroups.FiniteGroups.IsolatedHall
public import Nyll.ProCGroups.GroupTheory.FrobeniusAction

/-!
# The centralizer criterion for finite Frobenius groups

A Sylow subgroup acts by conjugation on the candidate kernel. When
its prime divides the kernel order, counting fixed points gives a
nonidentity fixed element, so the Sylow subgroup lies in the kernel.
-/

@[expose] public section

namespace ProCGroups

open _root_.Subgroup MulAction

variable {G : Type*} [Group G] [Finite G] {K H : Subgroup G}

/-- A proper nontrivial normal subgroup of a finite group containing
the centralizers of all its nonidentity elements. -/
structure IsFiniteFrobeniusKernel [Finite G] (K : Subgroup G) : Prop where
  /-- The kernel is nontrivial. -/
  ne_bot : K ≠ ⊥
  /-- The complement is nontrivial. -/
  ne_top : K ≠ ⊤
  /-- The kernel is normal in the ambient group. -/
  normal : K.Normal
  /-- No element outside the kernel centralizes a nonidentity element of it. -/
  centralizer_le : ∀ k ∈ K, k ≠ 1 → centralizer ({k} : Set G) ≤ K

/-- The subgroup obtained from an isolated complement satisfies the
centralizer criterion. -/
theorem IsIsolatedSubgroup.isFiniteFrobeniusKernel (h : IsIsolatedSubgroup H) :
    IsFiniteFrobeniusKernel h.kernel := by
  have hc := h.kernel_isComplement
  refine ⟨?_, ?_, inferInstance, fun _ ↦ h.centralizer_le rfl⟩
  · intro he
    rw [he] at hc
    exact h.ne_top (isComplement'_bot_left.mp hc)
  · intro he
    rw [he] at hc
    exact h.ne_bot (isComplement'_top_left.mp hc)

namespace IsFiniteFrobeniusKernel

/-- The centralizer condition forces the kernel to be Hall. -/
theorem isFiniteHall (h : IsFiniteFrobeniusKernel K) : IsFiniteHall {p | p ∣ Nat.card K} K := by
  refine ⟨fun _ _ hn hd ↦ hn hd, ?_⟩
  intro p hp hn hd
  have hk : p ∣ Nat.card K := of_not_not hn
  have : Fact p.Prime := ⟨hp⟩
  have := h.normal
  let S : Sylow p G := default
  let ρ : S →* MulAut K := MulAut.conjNormal.comp S.toSubgroup.subtype
  let := MulAction.compHom K ρ
  obtain ⟨x, hx, hx'⟩ := S.isPGroup.exists_fixed_point_of_prime_dvd_card_of_fixed_point K
    hk (a := 1) (fun s ↦ map_one (ρ s))
  apply S.not_dvd_index
  apply hd.trans
  apply index_dvd_of_le
  intro g hg
  apply h.centralizer_le _ x.property (fun he ↦ hx' (Subtype.ext he.symm))
  apply mem_centralizer_iff.mpr
  rintro _ rfl
  exact (mul_inv_eq_iff_eq_mul.mp
    (show g * x.val * g⁻¹ = x.val from congrArg Subtype.val (hx ⟨g, hg⟩))).symm

/-- Every complement of a Frobenius kernel is isolated. -/
theorem isolated_of_complement (h : IsFiniteFrobeniusKernel K) (hc : K.IsComplement' H) :
    IsIsolatedSubgroup H := by
  have := h.normal
  have hb : H ≠ ⊥ := fun he ↦ h.ne_top (isComplement'_bot_right.mp (he ▸ hc))
  have ht : H ≠ ⊤ := fun he ↦ h.ne_bot (isComplement'_top_right.mp (he ▸ hc))
  apply (isIsolatedSubgroup_iff_fixedPointFree hb ht hc).mpr
  intro a ha hn k hk he
  by_contra he'
  apply hn
  apply disjoint_def.mp hc.disjoint _ ha
  apply h.centralizer_le k hk he'
  apply mem_centralizer_iff.mpr
  rintro _ rfl
  exact he.symm

/-- Existence of an isolated complement follows by Schur–Zassenhaus. -/
theorem exists_isolated_complement (h : IsFiniteFrobeniusKernel K) :
    ∃ H : Subgroup G, K.IsComplement' H ∧ IsIsolatedSubgroup H := by
  have := h.normal
  obtain ⟨H, hh⟩ := h.isFiniteHall.exists_complementary_hall
  have hc := h.isFiniteHall.isComplement hh
  exact ⟨H, hc, h.isolated_of_complement hc⟩

end IsFiniteFrobeniusKernel

/-- **Ribes–Zalesskii, Theorem 4.6.1(b).** A finite group has a
Frobenius complement exactly when it has a Frobenius kernel. -/
theorem exists_isolated_iff_exists_frobeniusKernel :
    (∃ H : Subgroup G, IsIsolatedSubgroup H) ↔ ∃ K : Subgroup G, IsFiniteFrobeniusKernel K := by
  refine ⟨fun ⟨_, h⟩ ↦ ⟨_, h.isFiniteFrobeniusKernel⟩, ?_⟩
  rintro ⟨_, h⟩
  obtain ⟨H, _, hi⟩ := h.exists_isolated_complement
  exact ⟨H, hi⟩

end ProCGroups
