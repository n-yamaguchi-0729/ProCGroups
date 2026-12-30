/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.NumberTheory.Padics.ProperSpace
public import Mathlib.Topology.MetricSpace.Ultra.TotallySeparated
public import Nyll.ProCGroups.FiniteGroups.StandardClasses
public import Nyll.ProCGroups.FreeProC.InvariantBases.NoInvariantBasis

/-!
# The example of the space of q-adic integers
-/

@[expose] public section

namespace ProCGroups.FreeProC

open FiniteGroupClass

variable (p q : ℕ) [Fact p.Prime] [Fact q.Prime]

/-- In the free pro-`p` group on the space of `q`-adic integers every
converging basis is moved by some homeomorphism of that space. The
two primes may coincide. -/
theorem exists_homeomorph_moving_padic_basis
    {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F]
    [CompactSpace F] [T2Space F] [TotallyDisconnectedSpace F] {ι : ℤ_[q] → F}
    (hι : IsEpimorphicallyFreeProCGroupOnSpace (pGroup p) ι)
    {I : Type} {μ : I → F}
    (hμ : IsEpimorphicallyFreeProCGroupOnConvergingSet (C := pGroup p) I F μ) :
    ∃ (e : ℤ_[q] ≃ₜ ℤ_[q]) (i : I), hι.inducedAut e (μ i) ∉ Set.range μ := by
  have : Infinite ℤ_[q] := Infinite.of_injective (Nat.cast : ℕ → ℤ_[q]) Nat.cast_injective
  have hp : pGroup p (Multiplicative (ZMod p)) := by
    refine ⟨inferInstance, IsPGroup.of_card (n := 1) ?_⟩
    rw [pow_one, Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]
  by_contra h
  apply hι.not_invariant hμ (pGroup_formation p) hp
  intro e x hx
  obtain ⟨i, rfl⟩ := hx
  exact Classical.byContradiction fun hn ↦ h ⟨e, i, hn⟩

/-- The canonical free pro-`p` group on the `q`-adic integers has
converging bases, all of which are moved by space automorphisms. -/
theorem exists_free_group_without_invariant_basis :
    ∃ (F : ProCGrp (pGroup p)) (ι : ℤ_[q] → F)
      (hι : IsEpimorphicallyFreeProCGroupOnSpace (pGroup p) ι),
      (∃ (I : Type) (μ : I → F),
        IsEpimorphicallyFreeProCGroupOnConvergingSet (C := pGroup p) I F μ) ∧
      (∀ (I : Type) (μ : I → F),
        IsEpimorphicallyFreeProCGroupOnConvergingSet (C := pGroup p) I F μ →
        ∃ (e : ℤ_[q] ≃ₜ ℤ_[q]) (i : I), hι.inducedAut e (μ i) ∉ Set.range μ) := by
  have : Infinite ℤ_[q] := Infinite.of_injective (Nat.cast : ℕ → ℤ_[q]) Nat.cast_injective
  have hι := Space.unpointedFree (pGroup_formation p) ℤ_[q]
  obtain ⟨I, _, μ, hμ⟩ := hι.isFreeOfRank_rho (pGroup_formation p)
  exact ⟨Space.groupOn (pGroup_formation p) (∅ : Set ℤ_[q]), _, hι, ⟨I, μ, hμ⟩,
    fun _ _ ↦ exists_homeomorph_moving_padic_basis p q hι⟩

end ProCGroups.FreeProC
