/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.Order.PrimaryProcyclic
public import Nyll.ProCGroups.Order.PrimaryProductOrder
public import Nyll.GaloisCohomology.ProfiniteIntegers.ProfiniteIntegerPrimeProduct

/-!
# Products of procyclic groups at distinct primes

The diagonal integers are dense in the full product of p-adic integers
by the Chinese remainder theorem. Restricting coordinates and then taking
quotients shows that every product with one procyclic pro-p factor at each
selected prime is procyclic.
-/

@[expose] public section

namespace ProCGroups

open ProC Generation

attribute [local instance] primaryCoordinatePrimeFact

/-- The product of p-adic integers over an arbitrary subset of the primes
is procyclic. -/
theorem hasCyclicOpenNormalBasis_padicProduct (S : Set Nat.Primes) :
    HasCyclicOpenNormalBasis (∀ p : S, Multiplicative ℤ_[p.val.val]) := by
  classical
  let r : ClassFormation.ProfiniteIntegerPrimeProduct → ∀ p : S, ℤ_[p.val.val] :=
    fun x p ↦ x p.val
  have hs : Function.Surjective r := by
    intro y
    refine ⟨fun p ↦ if hp : p ∈ S then y ⟨p, hp⟩ else 0, ?_⟩
    funext p
    exact dite_eq_left p.property
  have hc : Continuous r := continuous_pi fun p ↦ continuous_apply p.val
  have hd := hs.denseRange.comp ClassFormation.denseRange_intCast_profiniteIntegerPrimeProduct hc
  let f : Multiplicative ℤ →* (∀ p : S, Multiplicative ℤ_[p.val.val]) :=
    MonoidHom.pi fun p ↦ (Int.castRingHom ℤ_[p.val.val]).toAddMonoidHom.toMultiplicative
  have hf : DenseRange f := hd
  exact hasCyclicOpenNormalBasis_of_topologicallyGenerates_singleton
    (topologicallyGenerates_singleton_of_denseRange_mint f hf)

/-- **Ribes–Zalesskii, §2.7.** A product of procyclic pro-p groups over
different primes is procyclic. This includes an empty family of groups. -/
theorem hasCyclicOpenNormalBasis_of_primary_product {S : Set Nat.Primes} (G : S → Type*)
    [∀ p, Group (G p)] [∀ p, TopologicalSpace (G p)] [∀ p, IsTopologicalGroup (G p)]
    [∀ p, CompactSpace (G p)] [∀ p, T2Space (G p)] [∀ p, TotallyDisconnectedSpace (G p)]
    (hc : ∀ p, HasCyclicOpenNormalBasis (G p))
    (hp : ∀ p : S, HasPGroupOpenNormalBasis p.val.val (G p)) :
    HasCyclicOpenNormalBasis (∀ p, G p) := by
  have h (p : S) := ((hc p).exists_padicInt_surjective_iff p.val.val).mpr (hp p)
  choose f hf using h
  let g : (∀ p : S, Multiplicative ℤ_[p.val.val]) →ₜ* (∀ p, G p) :=
    { toMonoidHom := MonoidHom.pi fun p ↦ (f p).toMonoidHom.comp (Pi.evalMonoidHom _ p)
      continuous_toFun := continuous_pi fun p ↦ (f p).continuous.comp (continuous_apply p) }
  exact (hasCyclicOpenNormalBasis_padicProduct S).of_surjective g
    (Function.Surjective.piMap (f := fun p ↦ ⇑(f p)) hf)

end ProCGroups
