/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ProCGroups.Abelian.FiniteQuotientDescent
public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.Topology.DiscreteSubset

/-! # Bounds and descent from one fibre on a dense set -/

public section

namespace ProCGroups.Abelian

variable {Γ F A : Type*} [Group Γ] [TopologicalSpace Γ] [Group F]
    [TopologicalSpace F] [DiscreteTopology F] [CommGroup A]
    [TopologicalSpace A] [DiscreteTopology A] {S : Set Γ}
    (hS : Dense S) (f : Γ →ₜ* F) (χ : Γ →ₜ* A)

include hS

/-- A bound on the character at dense test elements over a single value
of the quotient controls the entire kernel of the quotient. -/
theorem pow_eq_one_on_ker_of_dense_fibre (t : Γ) {n : ℕ}
    (h : ∀ x ∈ S, f x = f t → χ x ^ n = 1) (a : Γ) (ha : f a = 1) : χ a ^ n = 1 := by
  have h' (g : Γ) (hg : f g = f t) : χ g ^ n = 1 := by
    have ho : IsOpen (f ⁻¹' {f t} ∩ χ ⁻¹' {χ g}) :=
      ((isOpen_discrete _).preimage f.continuous).inter
        ((isOpen_discrete _).preimage χ.continuous)
    obtain ⟨x, hx, hxf, hχ⟩ := hS.exists_mem_open ho ⟨g, hg, rfl⟩
    rw [← show χ x = χ g from hχ]
    exact h x hx hxf
  have he := h' (a * t) (by rw [map_mul, ha, one_mul])
  rwa [map_mul, mul_pow, h' t rfl, mul_one] at he

/-- A single fibre suffices for uniform boundedness. This only uses
density of test elements and needs no estimate of their frequency. -/
theorem pow_card_mul_eq_one_of_dense_fibre (t : Γ) {n : ℕ}
    (h : ∀ x ∈ S, f x = f t → χ x ^ n = 1) (a : Γ) :
    χ a ^ (Nat.card F * n) = 1 := by
  rw [pow_mul, ← map_pow]
  exact pow_eq_one_on_ker_of_dense_fibre hS f χ t h _ (by rw [map_pow, pow_card_eq_one'])

/-- If a character is constant on the test elements in a single fibre,
it factors through the quotient. -/
theorem existsUnique_factor_of_dense_fibre [CompactSpace Γ] (hf : Function.Surjective f)
    (t : Γ) (h : ∀ x ∈ S, f x = f t → χ x = 1) :
    ∃! ψ : F →ₜ* A, ψ.comp f = χ := by
  apply existsUnique_continuous_factor_of_ker_le f hf χ
  intro a ha
  have e := pow_eq_one_on_ker_of_dense_fibre hS f χ t (n := 1)
    (fun x hx he ↦ by rw [pow_one]; exact h x hx he) a ha
  rw [pow_one] at e
  exact e

end ProCGroups.Abelian
