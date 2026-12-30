/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.Order.PadicProducts
public import Nyll.ProCGroups.Order.PrimaryProductOrder

/-!
# Explicit primary models of procyclic groups

An explicit representative of each isomorphism class from Ribes–Zalesskii,
Theorem 2.7.2(a), is the product of one finite cyclic residue group or
p-adic integer group at every prime of nonzero exponent.
-/

@[expose] public section

noncomputable section

namespace ProCGroups

open ProC Supernatural

attribute [local instance] primaryCoordinatePrimeFact

/-- The procyclic group of prime-power order in its standard realization. -/
def primaryCyclicGroup (p : Nat.Primes) (e : ℕ∞) : ProfiniteGrp.{0} :=
  ENat.recTopCoe (C := fun _ ↦ ProfiniteGrp.{0})
    (ProfiniteGrp.of (Multiplicative ℤ_[p.val]))
    (fun k ↦ ProfiniteGrp.of (Multiplicative (ZMod (p.val ^ k)))) e

/-- At finite exponent the primary model is the finite cyclic residue group. -/
theorem primaryCyclicGroup_natCast (p : Nat.Primes) (k : ℕ) :
    primaryCyclicGroup p k = ProfiniteGrp.of (Multiplicative (ZMod (p.val ^ k))) :=
  ENat.recTopCoe_natCast _ _ _

/-- At infinite exponent the primary model is the p-adic integer group. -/
theorem primaryCyclicGroup_top (p : Nat.Primes) :
    primaryCyclicGroup p ⊤ = ProfiniteGrp.of (Multiplicative ℤ_[p.val]) :=
  ENat.recTopCoe_top _ _

/-- All the standard primary models are procyclic. -/
theorem hasCyclicOpenNormalBasis_primaryCyclicGroup (p : Nat.Primes) (e : ℕ∞) :
    HasCyclicOpenNormalBasis (primaryCyclicGroup p e) := by
  cases e using ENat.recTopCoe with
  | top => exact hasCyclicOpenNormalBasis_padicInt p.val
  | coe k => exact HasCyclicOpenNormalBasis.of_isCyclic (Multiplicative (ZMod (p.val ^ k)))

/-- The standard primary model has the specified prime-power order. -/
theorem supernaturalOrder_primaryCyclicGroup (p : Nat.Primes) (e : ℕ∞) :
    supernaturalOrder (primaryCyclicGroup p e) = primePower p e := by
  cases e using ENat.recTopCoe with
  | top => exact supernaturalOrder_padicInt p.val
  | coe k => exact (supernaturalOrder_zmod (p.val ^ k)).trans (ofNat_prime_pow p k)

/-- The product realization of a procyclic group, omitting trivial factors. -/
def procyclicGroup (n : Supernatural) : ProfiniteGrp.{0} :=
  ProfiniteGrp.of (∀ p : Function.support n, primaryCyclicGroup p.val (n p.val))

/-- The product realization is procyclic. -/
theorem hasCyclicOpenNormalBasis_procyclicGroup (n : Supernatural) :
    HasCyclicOpenNormalBasis (procyclicGroup n) := by
  refine hasCyclicOpenNormalBasis_of_primary_product
    (fun p : Function.support n ↦ primaryCyclicGroup p.val (n p.val))
    (fun p ↦ hasCyclicOpenNormalBasis_primaryCyclicGroup p.val (n p.val)) (fun p ↦ ?_)
  exact (hasPGroupBasis_iff_order_primePower p.val).mpr
    ⟨n p.val, supernaturalOrder_primaryCyclicGroup _ _⟩

/-- The product realization has the prescribed supernatural order. -/
theorem supernaturalOrder_procyclicGroup (n : Supernatural) :
    supernaturalOrder (procyclicGroup n) = n :=
  (supernaturalOrder_primaryProduct
    (fun p : Function.support n ↦ primaryCyclicGroup p.val (n p.val)) n
    (fun p ↦ supernaturalOrder_primaryCyclicGroup p.val (n p.val))).trans Set.indicator_support

/-- Every procyclic profinite group is topologically isomorphic to the
product realization built from its supernatural order. -/
theorem ProC.HasCyclicOpenNormalBasis.equiv_procyclicGroup {G : Type*} [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
    [TotallyDisconnectedSpace G] (hG : HasCyclicOpenNormalBasis G) :
    Nonempty (G ≃ₜ* procyclicGroup (supernaturalOrder G)) :=
  (hG.equiv_iff_order_eq (hasCyclicOpenNormalBasis_procyclicGroup _)).mpr
    (supernaturalOrder_procyclicGroup _).symm

end ProCGroups
