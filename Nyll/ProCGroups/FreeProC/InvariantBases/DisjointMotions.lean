/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.FreeProC.InvariantBases.LocalInvolutions

/-!
# Nonconstant locally constant functions and disjoint motions
-/

@[expose] public section

namespace ProCGroups.FreeProC

universe u v

variable {X : Type u} [AddCommGroup X] [TopologicalSpace X] [IsTopologicalAddGroup X]
    [CompactSpace X] [T2Space X] [TotallyDisconnectedSpace X] [Infinite X]

/-- Any nonconstant continuous function into a discrete space changes
under two homeomorphisms with disjoint supports and also under their
composition. -/
theorem exists_disjoint_motions {A : Type v} [TopologicalSpace A] [DiscreteTopology A]
    {f : X → A} (hf : Continuous f) {x y : X} (hxy : f x ≠ f y) :
    ∃ e d : X ≃ₜ X, f ∘ e ≠ f ∧ f ∘ d ≠ f ∧ f ∘ (d.trans e) ≠ f ∧
      ∀ z, d z = z ∨ (e z = z ∧ e (d z) = d z) := by
  obtain ⟨a, hax, ha⟩ := exists_other_in_fiber hf x
  obtain ⟨b, hby, hb⟩ := exists_other_in_fiber hf y
  have hbx : b ≠ x := fun h ↦ hxy ((congrArg f h).symm.trans hb)
  have hay : a ≠ y := fun h ↦ hxy (ha.symm.trans (congrArg f h))
  let V := ({a, b} : Set X)ᶜ
  have hv : IsOpen V := (isClosed_singleton.insert a).isOpen_compl
  have hx : x ∈ V := fun h ↦ h.elim (Ne.symm hax) (Ne.symm hbx)
  have hy : y ∈ V := fun h ↦ h.elim (Ne.symm hay) (Ne.symm hby)
  obtain ⟨U, hu, hxu, hu'⟩ := exists_isClopen_mem_of_isOpen hv hx
  obtain ⟨W, hw, hyw, hw'⟩ := exists_isClopen_mem_of_isOpen hv hy
  let T := U ∪ W
  have ht : IsClopen T := hu.union hw
  have htv : T ⊆ V := Set.union_subset hu' hw'
  have hxt : x ∈ T := Or.inl hxu
  have hyt : y ∈ T := Or.inr hyw
  have hat : a ∉ T := fun h ↦ htv h (Or.inl rfl)
  have hbt : b ∉ T := fun h ↦ htv h (Or.inr rfl)
  obtain ⟨e, _, he, he'⟩ := exists_clopen_involution ht hxt hyt
  obtain ⟨d, _, hd, hd'⟩ := exists_clopen_involution ht.compl hat hbt
  have hd₀ (z) (hz : z ∈ T) : d z = z := hd' z fun h ↦ h hz
  refine ⟨e, d, ?_, ?_, ?_, ?_⟩
  · exact fun h ↦ hxy ((congrFun h x).symm.trans (congrArg f he))
  · exact fun h ↦ hxy (ha.symm.trans
      (((congrFun h a).symm.trans (congrArg f hd)).trans hb))
  · exact fun h ↦ hxy ((congrFun h x).symm.trans
      (congrArg f ((congrArg e (hd₀ x hxt)).trans he)))
  intro z
  by_cases hz : z ∈ T
  · exact Or.inl (hd₀ z hz)
  have hn : d z ∉ T := fun h ↦ hz ((d.injective (hd₀ _ h)) ▸ h)
  exact Or.inr ⟨he' z hz, he' _ hn⟩

end ProCGroups.FreeProC
