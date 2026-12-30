/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.NormalSubgroups.Accessible.Chains

/-!
# Countable accessible chains

A descending sequence of closed subgroups with normal steps yields an
accessible chain of length ω ending at its intersection.
-/

@[expose] public section

namespace ProCGroups.NormalSubgroups

open _root_.Subgroup Order Ordinal

universe u

variable {G : Type u} [Group G] [TopologicalSpace G] {H : Subgroup G}

/-- Complete a countable descending normal chain by its intersection
at the first infinite ordinal. -/
theorem exists_accessibleChain_of_sequence (a : ℕ → Subgroup G) (h₀ : a 0 = ⊤)
    (ha : Antitone a) (hc : ∀ n, IsClosed (a n : Set G))
    (hn : ∀ n, ((a (n + 1)).subgroupOf (a n)).Normal) :
    Nonempty (AccessibleChain (iInf a) ω) := by
  let s : Ordinal.{u} → Subgroup G :=
    fun i ↦ ⨅ j : {n : ℕ // (n : Ordinal.{u}) ≤ i}, a j.val
  have hle (i : Ordinal.{u}) (n : ℕ) (h : (n : Ordinal) ≤ i) : s i ≤ a n :=
    iInf_le (fun j : {m : ℕ // (m : Ordinal) ≤ i} ↦ a j.val) ⟨n, h⟩
  have hs (n : ℕ) : s n = a n :=
    le_antisymm (hle n n le_rfl)
      (le_iInf fun j ↦ ha (Nat.cast_le.mp j.property))
  have hd : Antitone s := fun _ _ h ↦ le_iInf fun j ↦
    hle _ j.val (j.property.trans h)
  have hf : s ω = iInf a :=
    le_antisymm (le_iInf fun n ↦ hle _ n (natCast_lt_omega0 n).le)
      (le_iInf fun j ↦ iInf_le _ j.val)
  refine ⟨⟨s, ?_, hf, ?_, fun _ _ h _ ↦ hd h, ?_, ?_⟩⟩
  · exact (show s 0 = a 0 by simpa only [Nat.cast_zero] using hs 0).trans h₀
  · intro i _
    dsimp only [s]
    rw [coe_iInf]
    exact isClosed_iInter fun j ↦ hc j.val
  · intro i hi
    obtain ⟨n, rfl⟩ := lt_omega0.mp hi
    rw [← Nat.cast_succ, hs, hs]
    exact hn n
  intro i hi hl
  have he := le_antisymm hi (omega0_le_of_isSuccLimit hl)
  subst i
  refine le_antisymm (le_iInf fun j ↦ hd j.property.le) ?_
  rw [hf]
  apply le_iInf
  intro n
  rw [← hs]
  exact iInf_le (fun j : Set.Iio (ω : Ordinal.{u}) ↦ s j.val) ⟨n, natCast_lt_omega0 n⟩

/-- Any countable descending chain of closed subgroups from G with
normal steps has accessible intersection. -/
theorem isAccessible_iInf_of_sequence (a : ℕ → Subgroup G) (h₀ : a 0 = ⊤)
    (ha : Antitone a) (hc : ∀ n, IsClosed (a n : Set G))
    (hn : ∀ n, ((a (n + 1)).subgroupOf (a n)).Normal) :
    IsAccessible (iInf a) :=
  ⟨ω, exists_accessibleChain_of_sequence a h₀ ha hc hn⟩

end ProCGroups.NormalSubgroups
