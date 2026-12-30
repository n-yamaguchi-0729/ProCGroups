/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ProCGroups.Abelian.DegreeCharacters

/-! # Uniform exponents and the remaining primary kernel -/

public section

namespace ProCGroups.Abelian

variable {A B : Type*} [AddCommGroup A] [AddCommGroup B] {ℓ : ℕ}
    {t : A}

local notation "T" => AddCircle (1 : ℚ)

/-- A primary character has finite image exactly when the exponents
annihilating its individual values can be chosen uniformly. -/
theorem IsPrimaryCharacter.finite_range_iff {χ : A →+ T}
    (hχ : IsPrimaryCharacter ℓ χ) (hℓ : ℓ.Prime) :
    (Set.range χ).Finite ↔ ∃ n : ℕ, ∀ a : A, ℓ ^ n • χ a = 0 := by
  constructor
  · intro hf
    have : Finite (Set.range χ) := hf.to_subtype
    have h (y : Set.range χ) : ∃ n : ℕ, ℓ ^ n • y.val = 0 := by
      obtain ⟨a, ha⟩ := y.property
      rw [← ha]
      exact hχ a
    choose n hn using h
    obtain ⟨m, hm⟩ := (Set.finite_range n).bddAbove
    refine ⟨m, fun a ↦ ?_⟩
    let y : Set.range χ := ⟨χ a, a, rfl⟩
    exact addOrderOf_dvd_iff_nsmul_eq_zero.mp
      ((addOrderOf_dvd_of_nsmul_eq_zero (hn y)).trans
        (pow_dvd_pow ℓ (hm (Set.mem_range_self y))))
  · rintro ⟨n, hn⟩
    refine (AddCircle.finite_torsion (1 : ℚ) (pow_pos hℓ.pos n)).subset ?_
    rintro _ ⟨a, rfl⟩
    exact hn a

/-- A continuous factor through a compact group forces uniform boundedness
for a discrete primary character. -/
theorem IsPrimaryCharacter.exists_uniform_exponent [TopologicalSpace B] [CompactSpace B]
    {χ : A →+ T} (hχ : IsPrimaryCharacter ℓ χ) (hℓ : ℓ.Prime)
    (f : A →+ B) (ψ : B →+ T) (hc : @Continuous B T _ ⊥ ψ) (he : ψ.comp f = χ) :
    ∃ n : ℕ, ∀ a : A, ℓ ^ n • χ a = 0 := by
  let : TopologicalSpace T := ⊥
  have : DiscreteTopology T := ⟨rfl⟩
  apply (hχ.finite_range_iff hℓ).mp
  refine (isCompact_range hc).finite_of_discrete.subset ?_
  rintro _ ⟨a, rfl⟩
  exact ⟨f a, DFunLike.congr_fun he a⟩

/-- Factorization away from a single prime leaves at most a primary
kernel at that prime, including when the source has infinite rank. -/
theorem ker_le_primaryComponent_of_primary_characters_away
    (f : A →+ B) (d : A →+ ℤ) (hker : f.ker ≤ d.ker) (ht : d t ≠ 0)
    {p : ℕ} (hp : p.Prime)
    (h : ∀ ℓ : ℕ, ℓ.Prime → ℓ ≠ p → ∀ χ : A →+ T, IsPrimaryCharacter ℓ χ → χ t = 0 →
      ∃ ψ : B →+ T, ψ.comp f = χ) : f.ker ≤ AddCommGroup.primaryComponent A p := by
  intro a ha
  have hnd {q : ℕ} (hq : q.Prime) (hne : q ≠ p) : ¬ q ∣ addOrderOf a :=
    not_dvd_addOrderOf_of_primary_characters f d hker ht hq (h q hq hne) a ha
  have hn : addOrderOf a ≠ 0 := by
    obtain ⟨q, hq, hprime⟩ := Nat.exists_infinite_primes (p + 1)
    exact fun e ↦ hnd hprime (Nat.ne_of_gt hq) (by rw [e]; exact dvd_zero _)
  obtain ⟨e, m, hm, he⟩ := Nat.exists_eq_pow_mul_and_not_dvd hn p hp.ne_one
  have hm1 : m = 1 := by
    by_contra hne
    obtain ⟨q, hq, hqm⟩ := Nat.exists_prime_and_dvd hne
    apply hnd hq (fun hqp ↦ hm (hqp ▸ hqm))
    rw [he]
    exact dvd_mul_of_dvd_right hqm _
  exact AddCommGroup.mem_primaryComponent.mpr ⟨e, by
    rw [← addOrderOf_dvd_iff_nsmul_eq_zero, he, hm1, mul_one]⟩

end ProCGroups.Abelian
