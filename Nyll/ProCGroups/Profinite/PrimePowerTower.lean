/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.Order.GaloisTower
public import Nyll.ProCGroups.Order.ProcyclicClassification
public import Nyll.ProCGroups.Order.PadicResidues
public import Nyll.ProCGroups.Profinite.FiniteSubfields
public import Nyll.ProCGroups.Profinite.FrobeniusGenerator

/-!
# The prime-power tower over a finite field

For any prime, including the characteristic, the tower of extensions
of prime-power degree gives the corresponding adic integer group.
The isomorphism is normalized by arithmetic Frobenius.
-/

@[expose] public section

namespace ProCGroups

open Supernatural FiniteField Generation

variable {k Ω : Type*} [Field k] [Field Ω] [Algebra k Ω] [Algebra.IsAlgebraic k Ω]
  (q : ℕ) [Fact q.Prime] (F : ℕ → IntermediateField k Ω)
  (hF : ∀ n, Module.finrank k (F n) = q ^ n)

include hF in
/-- The fields of degree `q ^ n` are nested, and the Galois group of
their union has supernatural order `q ^ ∞`. -/
theorem supernaturalOrder_galois_primePowerTower [Finite k] :
    supernaturalOrder Gal((⨆ n, F n : IntermediateField k Ω)/k) =
      primePower ⟨q, Fact.out⟩ ⊤ := by
  have := isGalois_of_finite_base k Ω
  have : ∀ i, IsGalois k (F i) := fun i ↦ isGalois_of_finite_base k (F i)
  have : ∀ i, FiniteDimensional k (F i) :=
    fun i ↦ Module.finite_of_finrank_pos (by rw [hF]; exact pow_pos (Fact.out : q.Prime).pos i)
  have hm : Monotone F := by
    intro i j h
    rw [finiteSubfield_le_iff_degree_dvd, hF, hF]
    exact Nat.pow_dvd_pow q h
  rw [supernaturalOrder_galois_iSup_finite F hm.directed_le,
    ← iSup_ofNat_prime_pow ⟨q, Fact.out⟩]
  exact iSup_congr fun i ↦ congrArg ofNat (hF i)

include hF in
/-- **Ribes–Zalesskii, Example 2.11.2(2).** Frobenius corresponds
to the additive generator one under a unique topological isomorphism. -/
theorem existsUnique_padic_equiv_primePowerTower [Fintype k] :
    ∃! e : Gal((⨆ n, F n : IntermediateField k Ω)/k) ≃ₜ* Multiplicative ℤ_[q],
      e (frobeniusAlgEquivOfAlgebraic k _) = Multiplicative.ofAdd 1 := by
  have := isGalois_of_finite_base k (⨆ n, F n : IntermediateField k Ω)
  have hg : TopologicallyGenerates ({Multiplicative.ofAdd 1} : Set (Multiplicative ℤ_[q])) := by
    let f := (Int.castRingHom ℤ_[q]).toAddMonoidHom.toMultiplicative
    have hh := topologicallyGenerates_singleton_of_denseRange_mint f
      (show DenseRange f from PadicInt.denseRange_intCast)
    have h1 : f (Multiplicative.ofAdd 1) = Multiplicative.ofAdd 1 :=
      congrArg Multiplicative.ofAdd Int.cast_one
    rwa [h1] at hh
  exact existsUnique_equiv_of_generators_of_order_eq (topologicallyGenerates_frobenius k _) hg
    ((supernaturalOrder_galois_primePowerTower q F hF).trans (supernaturalOrder_padicInt q).symm)

/-- Realize the group of `q`-adic integers in any specified algebraic
closure of any finite field. The extension produced is Galois. -/
theorem exists_padic_galois_extension (k Ω : Type*) [Field k] [Finite k] [Field Ω]
    [Algebra k Ω] [IsAlgClosure k Ω] (q : ℕ) [Fact q.Prime] :
    ∃ L : IntermediateField k Ω, IsGalois k L ∧ Nonempty (Gal(L/k) ≃ₜ* Multiplicative ℤ_[q]) := by
  let := Fintype.ofFinite k
  have : IsAlgClosed Ω := IsAlgClosure.isAlgClosed k
  have : Algebra.IsAlgebraic k Ω := IsAlgClosure.isAlgebraic
  choose F h using fun n : ℕ ↦
    (existsUnique_finiteSubfield k Ω (q ^ n) (pow_pos (Fact.out : q.Prime).pos n)).exists
  obtain ⟨e, _, _⟩ := existsUnique_padic_equiv_primePowerTower q F h
  exact ⟨⨆ n, F n, isGalois_of_finite_base k _, ⟨e⟩⟩

end ProCGroups
