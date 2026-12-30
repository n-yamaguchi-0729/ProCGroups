/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ProCGroups.Abelian.PrimaryCharacters
public import Nyll.ProCGroups.Abelian.ComponentTopology
import Mathlib.Topology.Algebra.Group.ClosedSubgroup
import Mathlib.Topology.Algebra.Group.Compact
import Mathlib.GroupTheory.Index

/-! # Continuous primary characters of profinite abelian groups -/

public section

namespace ProCGroups.Abelian

variable {A : Type*} [AddCommGroup A] [TopologicalSpace A] [IsTopologicalAddGroup A]
    [CompactSpace A] [T2Space A] [TotallyDisconnectedSpace A]

local notation "T" => AddCircle (1 : ℚ)

/-- A point outside a closed subgroup is separated from it by a
continuous character of prime power order. -/
theorem exists_continuous_primary_of_notMem {H : AddSubgroup A}
    (hh : IsClosed (H : Set A)) {x : A} (hx : x ∉ H) :
    ∃ ℓ : ℕ, ℓ.Prime ∧ ∃ χ : A →+ T, IsPrimaryCharacter ℓ χ ∧
      @Continuous A T _ ⊥ χ ∧ H ≤ χ.ker ∧ χ x ≠ 0 := by
  have := nonarchimedean_of_totallyDisconnected A
  obtain ⟨V, hv⟩ := NonarchimedeanAddGroup.is_nonarchimedean
    ((fun a : A => x - a) ⁻¹' (H : Set A)ᶜ)
    ((hh.isOpen_compl.preimage (continuous_const.sub continuous_id)).mem_nhds
      (by change x - 0 ∉ H; rwa [sub_zero]))
  let K := H ⊔ V.toAddSubgroup
  have hk : x ∉ K := by
    intro h
    obtain ⟨a, ha, b, hb, he⟩ := AddSubgroup.mem_sup.mp h
    apply hv hb
    change x - b ∈ H
    rwa [← he, add_sub_cancel_right]
  obtain ⟨ℓ, hℓ, χ, hp, hχ, he⟩ := exists_primary_character_of_notMem hk
  have ho : IsOpen (K : Set A) := AddSubgroup.isOpen_mono le_sup_right V.isOpen
  have := QuotientAddGroup.discreteTopology ho
  let : TopologicalSpace T := ⊥
  refine ⟨ℓ, hℓ, χ, hp, ?_, le_sup_left.trans hχ, he⟩
  exact (show Continuous (QuotientAddGroup.lift K χ hχ) from continuous_of_discreteTopology).comp
    QuotientAddGroup.continuous_mk

/-- Two open subgroups may be used, one for the distinguished prime,
the other for all remaining primes. -/
theorem isOpen_of_primary_annihilation (H : AddSubgroup A) (hh : IsClosed (H : Set A))
    (p : ℕ) (U V : AddSubgroup A) (hu : IsOpen (U : Set A)) (hv : IsOpen (V : Set A))
    (h : ∀ ℓ : ℕ, ℓ.Prime → ∀ χ : A →+ T, IsPrimaryCharacter ℓ χ →
      @Continuous A T _ ⊥ χ → H ≤ χ.ker → (if ℓ = p then U else V) ≤ χ.ker) :
    IsOpen (H : Set A) := by
  apply AddSubgroup.isOpen_mono (H₁ := U ⊓ V) _ (hu.inter hv)
  intro x hx
  by_contra hn
  obtain ⟨ℓ, hℓ, χ, hp, hc, hk, he⟩ := exists_continuous_primary_of_notMem hh hn
  apply he
  apply h ℓ hℓ χ hp hc hk
  split
  · exact hx.1
  · exact hx.2

omit [T2Space A] [TotallyDisconnectedSpace A] in
/-- An open homomorphic image of a compact group sends its open
subgroups to open subgroups of the target. -/
theorem isOpen_map_of_open_range {B : Type*} [AddCommGroup B] [TopologicalSpace B]
    [IsTopologicalAddGroup B] [T2Space B] [CompactSpace B]
    (F : A →+ B) (hc : Continuous F) (ho : IsOpen (Set.range F)) (V : OpenAddSubgroup A) :
    IsOpen (V.toAddSubgroup.map F : Set B) := by
  have hi : (V.toAddSubgroup.map F).FiniteIndex := by
    constructor
    rw [AddSubgroup.index_map]
    have := AddSubgroup.quotient_finite_of_isOpen F.range ho
    have := AddSubgroup.quotient_finite_of_isOpen (V.toAddSubgroup ⊔ F.ker)
      (AddSubgroup.isOpen_mono le_sup_left V.isOpen)
    exact mul_ne_zero AddSubgroup.index_ne_zero_of_finite AddSubgroup.index_ne_zero_of_finite
  exact AddSubgroup.isOpen_of_isClosed_of_finiteIndex _ (V.isClosed.isCompact.image hc).isClosed

end ProCGroups.Abelian
