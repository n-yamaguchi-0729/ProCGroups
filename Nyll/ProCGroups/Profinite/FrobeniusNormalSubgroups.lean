/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.FiniteGroups.FrobeniusKernelCriterion
public import Nyll.ProCGroups.Profinite.FiniteFrobeniusImages
public import Nyll.ProCGroups.Profinite.FrobeniusCommutators

/-!
# Normal subgroups of Frobenius groups

A normal subgroup meeting the complement nontrivially contains the
entire kernel by surjectivity of the commutator map. No closedness
assumption on that normal subgroup is needed.
-/

@[expose] public section

namespace ProCGroups

open _root_.Subgroup ProC.OpenNormalSubgroup

variable {G : Type*} [Group G] {K H N : Subgroup G}

/-- Every abstract normal subgroup of a profinite Frobenius group
contains its kernel or is contained in its kernel. -/
theorem IsIsolatedSubgroup.normal_le_or_ge [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G] {σ : Set ℕ}
    [K.Normal] [hn : N.Normal] (h : IsIsolatedSubgroup H)
    (hh : IsProfiniteHall σ H) (hk : IsProfiniteHall σᶜ K) : N ≤ K ∨ K ≤ N := by
  by_cases he : ∃ a ∈ H, a ∈ N ∧ a ≠ 1
  · obtain ⟨a, ha, hm, hne⟩ := he
    have hc := (hh.isComplement hk).symm
    have hs := (h.fixedPointFree hc.disjoint).surjective_commutatorMap hk hh.isClosed hc ha hne
    right
    intro x hx
    obtain ⟨b, hb⟩ := hs ⟨x, hx⟩
    have he : b.val / (a * b.val * a⁻¹) = x := congrArg Subtype.val hb
    rw [← he, div_eq_mul_inv, mul_inv_rev, inv_inv, mul_inv_rev, ← mul_assoc, ← mul_assoc]
    exact N.mul_mem (hn.conj_mem _ hm _) (N.inv_mem hm)
  left
  intro x hx
  rw [← SetLike.mem_coe, h.eq_frobeniusKernelSet hh hk]
  intro a ha
  by_contra hne
  exact he ⟨_, ha, hn.conj_mem _ hx a, fun hu ↦ hne
    ((MulAut.conj a).injective (hu.trans (map_one _).symm))⟩

namespace IsFiniteFrobeniusKernel

variable [Finite G]

/-- **Ribes–Zalesskii, Theorem 4.6.1(e).** The normal subgroup
dichotomy for a finite Frobenius kernel. -/
theorem normal_le_or_ge [N.Normal] (h : IsFiniteFrobeniusKernel K) : N ≤ K ∨ K ≤ N := by
  let : TopologicalSpace G := ⊥
  have : DiscreteTopology G := ⟨rfl⟩
  have := h.normal
  obtain ⟨H, hc, hi⟩ := h.exists_isolated_complement
  exact hi.normal_le_or_ge hi.isFiniteHall.profinite
    (hi.isFiniteHall.complement hc.symm).profinite

/-- Any quotient in which the finite Frobenius kernel survives is
Frobenius, with kernel the image of the given kernel. -/
theorem map_of_ne_bot {Q : Type*} [Group Q] [Finite Q] (h : IsFiniteFrobeniusKernel K)
    (f : G →* Q) (hf : Function.Surjective f) (hk : K.map f ≠ ⊥) :
    IsFiniteFrobeniusKernel (K.map f) := by
  let : TopologicalSpace G := ⊥
  have : DiscreteTopology G := ⟨rfl⟩
  let : TopologicalSpace Q := ⊥
  have : DiscreteTopology Q := ⟨rfl⟩
  have := h.normal
  have := h.normal.map f hf
  obtain ⟨H, hc, hi⟩ := h.exists_isolated_complement
  have hc' := (h.isFiniteHall.map f hf).isComplement ((h.isFiniteHall.complement hc).map f hf)
  have ht : H.map f ≠ ⊤ := fun he ↦ hk (isComplement'_top_right.mp (he ▸ hc'))
  have hi' := hi.map_of_ne_top hi.isFiniteHall.profinite
    ⟨f, continuous_of_discreteTopology⟩ hf ht
  rw [hi'.eq_kernel_of_complement hc']
  exact hi'.isFiniteFrobeniusKernel

/-- Quotienting by a normal subgroup strictly inside a Frobenius
kernel preserves the Frobenius structure. -/
theorem quotient_of_lt [N.Normal] (h : IsFiniteFrobeniusKernel K) (hn : N < K) :
    IsFiniteFrobeniusKernel (K.map (QuotientGroup.mk' N)) := by
  apply h.map_of_ne_bot _ (QuotientGroup.mk'_surjective N)
  rw [Ne, K.map_eq_bot_iff, QuotientGroup.ker_mk']
  exact hn.not_ge

end IsFiniteFrobeniusKernel

end ProCGroups
