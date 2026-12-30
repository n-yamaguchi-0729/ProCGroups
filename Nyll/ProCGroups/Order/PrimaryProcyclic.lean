/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.Order.ProcyclicClassification
public import Nyll.ProCGroups.Order.PadicResidues
public import Nyll.ProCGroups.Order.PrimeSupport

/-!
# Classification of procyclic pro-p groups

Ribes–Zalesskii, Proposition 2.7.1(a,c). The two types of groups are finite
cyclic residue groups and the full p-adic integer group. In both cases a
quotient presentation by the p-adic integers has a uniquely determined
closed kernel.
-/

@[expose] public section

namespace ProCGroups.ProC.HasCyclicOpenNormalBasis

open Supernatural

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G] (p : ℕ) [Fact p.Prime]

/-- A procyclic group of finite prime-power order is the cyclic residue
group of that order. -/
theorem equiv_zmod_prime_pow_iff (hG : HasCyclicOpenNormalBasis G) (n : ℕ) :
    Nonempty (G ≃ₜ* Multiplicative (ZMod (p ^ n))) ↔
      supernaturalOrder G = primePower ⟨p, Fact.out⟩ n := by
  rw [hG.equiv_iff_order_eq (of_isCyclic _), supernaturalOrder_zmod]
  exact congrArg (supernaturalOrder G = ·) (ofNat_prime_pow ⟨p, Fact.out⟩ n) |>.to_iff

/-- A procyclic group of order `p ^ ∞` is the p-adic integer group. -/
theorem equiv_padicInt_iff (hG : HasCyclicOpenNormalBasis G) :
    Nonempty (G ≃ₜ* Multiplicative ℤ_[p]) ↔
      supernaturalOrder G = primePower ⟨p, Fact.out⟩ ⊤ := by
  rw [hG.equiv_iff_order_eq (hasCyclicOpenNormalBasis_padicInt p), supernaturalOrder_padicInt]

/-- A procyclic group whose order is a power of `p` has a unique closed
kernel when presented as a quotient of the p-adic integers. -/
theorem existsUnique_padicInt_quotient (hG : HasCyclicOpenNormalBasis G)
    {n : ℕ∞} (ho : supernaturalOrder G = primePower ⟨p, Fact.out⟩ n) :
    ∃! K : Subgroup (Multiplicative ℤ_[p]),
      IsClosed (K : Set (Multiplicative ℤ_[p])) ∧
      Nonempty (((Multiplicative ℤ_[p]) ⧸ K) ≃ₜ* G) := by
  apply (hasCyclicOpenNormalBasis_padicInt p).existsUnique_quotient_of_order_le hG
  let q : Nat.Primes := ⟨p, Fact.out⟩
  rw [ho, supernaturalOrder_padicInt]
  change primePower q n ≤ primePower q ⊤
  rw [primePower_le_iff, primePower_self]
  exact le_top

/-- The pro-p condition on a procyclic group is exactly the existence of
a continuous epimorphism from the p-adic integers. -/
theorem exists_padicInt_surjective_iff (hG : HasCyclicOpenNormalBasis G) :
    (∃ f : Multiplicative ℤ_[p] →ₜ* G, Function.Surjective f) ↔ HasPGroupOpenNormalBasis p G := by
  let q : Nat.Primes := ⟨p, Fact.out⟩
  rw [(hasCyclicOpenNormalBasis_padicInt p).exists_surjective_iff_order_le hG,
    supernaturalOrder_padicInt]
  change supernaturalOrder G ≤ primePower q ⊤ ↔ HasPGroupOpenNormalBasis q.val G
  rw [hasPGroupBasis_iff_order_primePower]
  refine ⟨fun h ↦ ⟨_, eq_primePower_of_le h⟩, ?_⟩
  rintro ⟨n, hn⟩
  rw [hn, primePower_le_iff, primePower_self]
  exact le_top

end ProCGroups.ProC.HasCyclicOpenNormalBasis
