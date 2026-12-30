/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.GaloisCohomology.Dimension.TopDegree.PrimeQuotient
public import Nyll.GaloisCohomology.Dimension.TopDegree.RightExactness
public import Nyll.GaloisCohomology.Dimension.PrimeSupport
public import Mathlib.RepresentationTheory.Homological.ContCohomology.LowDegree

/-!
# Nonvanishing in top degree for pro-p groups

The prime field detects the exact dimension, with degree zero
handled by invariants. Every nonzero finite primary module maps
onto this field, and the induced map in top degree is surjective.
-/

@[expose] public section

namespace ContinuousCohomology

open CategoryTheory TopRep ContRepresentation AddCommGroup
open ProCGroups ProCGroups.ProC ClassFieldTower.Cohomology

universe u

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {p : ℕ} [Fact p.Prime]

/-- The trivial prime-field coefficient object has nonzero
invariants, hence nonzero zeroth continuous cohomology. -/
theorem nontrivial_h0_trivial_prime :
    Nontrivial (continuousCohomology 0 (trivialIntegralZModPLifted p G)) := by
  let T := trivialIntegralZModPLifted p G
  let a : T.invariants := ⟨ULift.up (1 : ZMod p), fun _ ↦ rfl⟩
  have : Nontrivial T.invariants := nontrivial_of_ne a 0 fun he ↦
    one_ne_zero (congrArg (fun b : T.invariants ↦ b.val.down) he)
  exact (ConcreteCategory.bijective_of_isIso (zeroIso T).hom).2.nontrivial

variable [CompactSpace G]

/-- The trivial prime field has nonzero cohomology in the top degree
of a pro-p group of finite dimension, including dimension zero. -/
theorem nontrivial_top_trivial_of_proP (hG : HasPGroupOpenNormalBasis p G)
    {n : ℕ} (hd : dimension G = n) :
    Nontrivial (continuousCohomology n (trivialIntegralZModPLifted p G)) := by
  cases n with
  | zero => exact nontrivial_h0_trivial_prime
  | succ n =>
    rw [← not_subsingleton_iff_nontrivial]
    intro h
    have hle := (dimension_le_iff_trivial_of_proP hG n).mpr (fun x ↦ h.elim x 0)
    rw [hd] at hle
    exact (Nat.cast_lt.mpr n.lt_succ_self).not_ge hle

/-- **Ribes–Zalesskii, Corollary 7.1.7.** For a pro-p group of
dimension n, every nonzero finite discrete p-primary module has
nonzero nth continuous cohomology. The action can be nontrivial. -/
theorem nontrivial_top_of_proP (hG : HasPGroupOpenNormalBasis p G)
    {n : ℕ} (hd : dimension G = n)
    (A : TopRep.{u} ℤ G) [Finite A] [Nontrivial A] [DiscreteTopology A]
    (hA : Continuous (fun t : G × A ↦ A.ρ t.1 t.2)) (ht : primaryComponent A p = ⊤) :
    Nontrivial (continuousCohomology n A) := by
  have := nontrivial_top_trivial_of_proP hG hd
  have : DiscreteTopology (trivialIntegralZModPLifted p G) :=
    inferInstanceAs (DiscreteTopology (ULift.{u} (ZMod p)))
  have hp : pDimension G p ≤ n := by rw [← dimension_eq_pDimension_of_proP hG, hd]
  obtain ⟨f, hf⟩ := exists_surjective_trivial_prime_quotient hG A hA ht
  exact (surjective_top_map_of_primary hp f hf hA ht).nontrivial

end ContinuousCohomology
