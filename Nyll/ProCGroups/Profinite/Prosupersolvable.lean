/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.FiniteGroups.SupersolvableFormation
public import Nyll.ProCGroups.FiniteGroups.SupersolvableMaximal
public import Nyll.ProCGroups.Profinite.FrattiniOpenness

/-!
# Maximal subgroups and generation of prosupersolvable groups

The normal core of a maximal open subgroup realizes its index in a
finite supersolvable quotient. Prime indices give a uniform bound
whenever the finite quotients involve only a fixed finite set of primes.
-/

@[expose] public section

namespace ProCGroups

open ClassFieldTower.ProP ProC FiniteGroupClass FiniteGeneration

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]

/-- All maximal open subgroups of a prosupersolvable group have prime index. -/
theorem prime_index_of_prosupersolvable (hG : HasOpenNormalBasisInClass supersolvable G)
    {M : Subgroup G} (ho : IsOpen (M : Set G)) (hm : IsCoatom M) : Nat.Prime M.index := by
  obtain ⟨U, _, hm', he⟩ := Frattini.exists_maximal_finite_quotient ho hm
  have hQ := HasOpenNormalBasisInClass.quotient_mem supersolvable_formation hG U
  rw [← he]
  exact IsSupersolvable.prime_index hQ.2 hm'

/-- **Ribes–Zalesskii, Proposition 2.8.11.** A prosupersolvable group
supported on a finite set of primes is finitely generated exactly
when its Frattini subgroup is open. -/
theorem Frattini.finitelyGenerated_iff_isOpen_of_prosupersolvable_sigma
    [TotallyDisconnectedSpace G] (hG : HasOpenNormalBasisInClass supersolvable G)
    {σ : Set ℕ} (hσ : σ.Finite) (hs : HasOpenNormalBasisInClass (sigmaGroup σ) G) :
    TopologicallyFinitelyGenerated G ↔ IsOpen (profiniteFrattini G : Set G) := by
  obtain ⟨n, hn⟩ := hσ.bddAbove
  refine ⟨fun hg ↦ isOpen_of_bounded_maximal_index hg n ?_, finitelyGenerated_of_isOpen⟩
  intro M ho hm
  apply hn
  by_contra h
  have hp := prime_index_of_prosupersolvable hG ho hm
  obtain ⟨U, _, _, he⟩ := exists_maximal_finite_quotient ho hm
  have hQ := HasOpenNormalBasisInClass.quotient_mem (sigmaGroup_formation σ) hs U
  exact hQ.2 _ hp h (he ▸ (M.map (QuotientGroup.mk' (U : Subgroup G))).index_dvd_card)

end ProCGroups
