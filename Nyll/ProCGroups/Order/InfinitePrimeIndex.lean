/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.Order.PrimeComplements
public import Nyll.ProCGroups.Order.PadicResidues
public import Nyll.ProCGroups.Order.OrderHomomorphisms

/-!
# The infinite-exponent caveat in the index test

The direct product of the symmetric group on five letters with all
additive groups of p-adic integers has the prescribed indices, by
coordinate projection. It still maps onto a nonsolvable finite group.
-/

@[expose] public section

namespace ProCGroups

open ProC Supernatural FiniteGroupClass

private local instance (p : Nat.Primes) : Fact p.val.Prime := ⟨p.property⟩

/-- The bare index requirement before Ribes–Zalesskii, Proposition 2.3.10
does not imply prosolvability if infinite exponents are allowed. -/
theorem exists_not_prosolvable_with_prime_indices :
    ∃ (G : Type) (_ : Group G) (_ : TopologicalSpace G) (_ : IsTopologicalGroup G)
      (_ : CompactSpace G) (_ : T2Space G) (_ : TotallyDisconnectedSpace G),
      ¬HasOpenNormalBasisInClass solvable G ∧
      ∀ p : Nat.Primes, ∃ H : Subgroup G, IsClosed (H : Set G) ∧
        supernaturalIndex H = primePower p (supernaturalOrder G p) := by
  classical
  let S := Equiv.Perm (Fin 5)
  let : TopologicalSpace S := ⊥
  have : DiscreteTopology S := ⟨rfl⟩
  let A := fun p : Nat.Primes ↦ Multiplicative ℤ_[p.val]
  let G := S × (∀ p, A p)
  refine ⟨G, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, ?_, ?_⟩
  · intro h
    apply Equiv.Perm.not_isSolvable_fin_5
    apply FiniteGroups.solvable_of_prime_complements
    intro p hp
    obtain ⟨H, hh⟩ := prosolvable_iff_prime_complements.mp h p hp
    exact ⟨_, hh.finite_image (ContinuousMonoidHom.fst S (∀ p, A p))
      (fun s ↦ ⟨(s, 1), rfl⟩)⟩
  · intro p
    let f : G →ₜ* A p := ⟨(Pi.evalMonoidHom A p).comp (MonoidHom.snd _ _),
      (continuous_apply p).comp continuous_snd⟩
    have hs : Function.Surjective f := fun x ↦
      ⟨(1, Pi.mulSingle p x), Pi.mulSingle_eq_same p x⟩
    have he : supernaturalOrder (A p) = primePower p ⊤ := supernaturalOrder_padicInt p.val
    have ht : supernaturalOrder G p = ⊤ := by
      apply top_unique
      have h := supernaturalOrder_le_of_surjective f hs p
      rwa [he, primePower_self] at h
    refine ⟨f.toMonoidHom.ker, (isClosed_singleton (x := (1 : A p))).preimage f.continuous, ?_⟩
    rw [supernaturalIndex_ker f hs, he, ht]

end ProCGroups
