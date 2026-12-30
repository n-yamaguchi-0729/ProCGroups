/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.NormalSubgroups.SimpleRank.Monotonicity
public import Mathlib.Topology.Instances.ZMod

/-!
# Rank at a prime and invariance in the simple group

The isomorphism type of the finite simple group determines the rank.
In particular the p-rank is computed using any group of order p.
-/

@[expose] public section

namespace ProCGroups.NormalSubgroups

universe u v w

variable (G : Type u) [Group G] [TopologicalSpace G] [CompactSpace G]
  {S : Type v} [Group S] [TopologicalSpace S] [DiscreteTopology S]
  {T : Type w} [Group T] [TopologicalSpace T] [DiscreteTopology T]

/-- Postcomposing each coordinate with an epimorphism of finite groups
gives the corresponding comparison of ranks at a simple target. -/
theorem simpleRank_le_of_target_surjective [Finite T] [IsSimpleGroup T]
    (e : S →* T) (he : Function.Surjective e) :
    simpleRank S G ≤ simpleRank T G := by
  let f : (simpleBasis S G → S) →ₜ* (simpleBasis S G → T) :=
    jointHom fun i ↦ (⟨e, continuous_of_discreteTopology⟩ : S →ₜ* T).comp
      (SimpleProduct.coord _ i)
  have hf : Function.Surjective f :=
    Function.Surjective.piMap (f := fun _ ↦ ⇑e) (fun _ ↦ he)
  exact exists_surjective_power_iff.mp ⟨f.comp (simplePowerProjection S G),
    hf.comp (simplePowerProjection_surjective S G)⟩

/-- Isomorphic finite simple targets give the same rank. -/
theorem simpleRank_target_congr [Finite S] [Finite T] [IsSimpleGroup S] [IsSimpleGroup T]
    (e : S ≃* T) : simpleRank S G = simpleRank T G :=
  le_antisymm (simpleRank_le_of_target_surjective G e.toMonoidHom e.surjective)
    (simpleRank_le_of_target_surjective G e.symm.toMonoidHom e.symm.surjective)

/-- The p-rank of a profinite group in the sense of Ribes–Zalesskii, §8.2. -/
noncomputable def pRank (p : ℕ) (G : Type u) [Group G] [TopologicalSpace G] [CompactSpace G] :
    Cardinal.{u} :=
  simpleRank (Multiplicative (ZMod p)) G

/-- The multiplicative copy of the residue group has the expected order. -/
theorem card_primeCyclic (p : ℕ) : Nat.card (Multiplicative (ZMod p)) = p :=
  (Nat.card_congr (Multiplicative.toAdd : Multiplicative (ZMod p) ≃ ZMod p)).trans
    (Nat.card_zmod p)

/-- The residue group at a prime is simple. -/
theorem isSimpleGroup_primeCyclic (p : ℕ) [Fact p.Prime] :
    IsSimpleGroup (Multiplicative (ZMod p)) :=
  isSimpleGroup_of_prime_card (card_primeCyclic p)

/-- Any discrete group of prime order can be used to compute the p-rank. -/
theorem pRank_eq_of_card {p : ℕ} [Fact p.Prime] (hS : Nat.card S = p) :
    pRank p G = simpleRank S G := by
  have : Finite S := Nat.finite_of_card_ne_zero (hS ▸ (Fact.out : p.Prime).ne_zero)
  have := isSimpleGroup_of_prime_card hS
  have := isSimpleGroup_primeCyclic p
  exact simpleRank_target_congr G (mulEquivOfPrimeCardEq (card_primeCyclic p) hS)

end ProCGroups.NormalSubgroups
