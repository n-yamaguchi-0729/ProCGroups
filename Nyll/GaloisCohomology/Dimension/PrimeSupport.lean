/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.GaloisCohomology.Dimension.ProPCriterion
public import Nyll.GaloisCohomology.Topology.ContinuousH1CoprimeNormalImage
public import Nyll.GaloisCohomology.Topology.ContinuousNormalSubgroupH1
public import Nyll.ProCGroups.Order.PrimeSupport

/-!
# Primes outside the supernatural order

The kernel of the finite affine action associated to a crossed homomorphism
trivializes both the linear action and the cocycle. When this kernel has
index prime to p, restriction already detects the class.
-/

@[expose] public section

noncomputable section
universe u
open CategoryTheory TopRep AddCommGroup

namespace ContinuousCohomology

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

open ProCGroups ProCGroups.ProC ClassFieldTower.Cohomology

variable [CompactSpace G] {p : ℕ} [Fact p.Prime]

/-- A prime outside the support of the supernatural order has dimension zero. -/
theorem pDimension_eq_zero_of_not_mem_primeSupport
    (hG : p ∉ (supernaturalOrder G).primeSupport) : pDimension G p = 0 := by
  refine le_antisymm ?_ zero_le
  have hp := Fact.out (p := p.Prime)
  rw [← Nat.cast_zero (R := ℕ∞), pDimension_le_iff_finite hp]
  intro A _ _ hA he x
  obtain ⟨z, rfl⟩ := π_surjective A 1 x
  let c := crossedHomOfCocycle A z
  let f := crossedAffinePerm A c
  have hker : IsOpen (f.ker : Set G) :=
    (crossedAffinePerm_locallyConstant A hA c).isOpen_fiber 1
  let H : OpenSubgroup G := ⟨f.ker, hker⟩
  have : H.toSubgroup.Normal := inferInstanceAs f.ker.Normal
  let U : OpenNormalSubgroup G := ⟨H, this⟩
  have hi : ¬p ∣ H.toSubgroup.index := by
    rw [Subgroup.index_eq_card]
    exact fun hd ↦ hG (mem_primeSupport_order_iff.mpr ⟨hp, U, hd⟩)
  have hfix (g : H.toSubgroup) (a : A) : c.toFun g + A.ρ g a = a :=
    DFunLike.congr_fun (show f g = 1 from g.property) a
  have hc (g : H.toSubgroup) : c.toFun g = 0 := by
    simpa only [map_zero, add_zero] using hfix g 0
  have ht (g : H.toSubgroup) (a : A) : A.ρ g a = a := by
    simpa only [hc, zero_add] using hfix g a
  apply (normalOpenH1RestrictionEquiv A H ht p he hi).injective
  apply normalOpenInvariantCharacterEval_injective
  intro g
  rw [map_zero, map_zero, normalOpenH1RestrictionEquiv_π_apply]
  exact hc g

/-- For pro-p groups all other prime dimensions vanish. -/
theorem pDimension_eq_zero_of_proP {q : ℕ} [Fact q.Prime]
    (hG : HasOpenNormalBasisInClass (FiniteGroupClass.pGroup p) G) (hne : q ≠ p) :
    pDimension G q = 0 := by
  apply pDimension_eq_zero_of_not_mem_primeSupport
  intro h
  obtain ⟨hq, U, hd⟩ := mem_primeSupport_order_iff.mp h
  obtain ⟨m, hm⟩ := (hG.quotient_mem (FiniteGroupClass.pGroup_formation p) U).2.exists_card_eq
  rw [hm] at hd
  exact hne ((Nat.prime_dvd_prime_iff_eq hq (Fact.out : p.Prime)).mp (hq.dvd_of_dvd_pow hd))

/-- For a pro-p group, cohomological dimension is its p-dimension. -/
theorem dimension_eq_pDimension_of_proP
    (hG : HasOpenNormalBasisInClass (FiniteGroupClass.pGroup p) G) :
    dimension G = pDimension G p := by
  apply le_antisymm _ (le_iSup (fun q : Nat.Primes ↦ pDimension G q.val) ⟨p, Fact.out⟩)
  refine iSup_le fun q ↦ ?_
  by_cases h : q.val = p
  · rw [h]
  · have : Fact q.val.Prime := ⟨q.property⟩
    exact (pDimension_eq_zero_of_proP hG h).le.trans zero_le

/-- Ribes–Zalesskii, Corollary 7.1.6. One trivial coefficient group in one
degree detects the full cohomological dimension of a pro-p group. -/
theorem dimension_le_iff_trivial_of_proP
    (hG : HasOpenNormalBasisInClass (FiniteGroupClass.pGroup p) G) (n : ℕ) :
    dimension G ≤ n ↔
      ∀ x : continuousCohomology (n + 1) (trivialIntegralZModPLifted p G), x = 0 := by
  rw [dimension_eq_pDimension_of_proP hG, pDimension_le_iff_trivial_of_proP hG]

end ContinuousCohomology
