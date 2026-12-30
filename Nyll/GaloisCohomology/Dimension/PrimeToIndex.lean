/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.GaloisCohomology.Dimension.OpenOvergroup
public import Nyll.GaloisCohomology.Dimension.ClosedSubgroup
public import Nyll.ProCGroups.Order.PrimeSupport

/-!
# Restriction to subgroups of index prime to p

A positive-degree class killed by restriction to a closed subgroup is
annihilated by the index of some open overgroup. This proves injectivity
on the entire primary part, also for infinite supernatural index.
-/

@[expose] public section

noncomputable section
universe u
open CategoryTheory TopRep AddCommGroup

namespace ContinuousCohomology

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

open ProCGroups

variable [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G]

variable {p : ℕ} (hp : p.Prime) (H : Subgroup G) (hH : IsClosed (H : Set G))
  (hi : p ∉ (supernaturalIndex H).primeSupport)

include hp hi in
omit [T2Space G] [TotallyDisconnectedSpace G] in
/-- An open overgroup of a subgroup of index prime to p also has index prime to p. -/
theorem not_dvd_index_of_overgroup (U : OpenSubgroup G) (hu : H ≤ U.toSubgroup) :
    ¬ p ∣ U.toSubgroup.index := by
  intro hd
  obtain ⟨hp', he⟩ := Supernatural.mem_primeSupport_ofNat.mpr ⟨hp, hd⟩
  have hle := ofNat_index_le_supernaturalIndex U.isOpen' hu
  exact hi ⟨hp', fun h ↦ he (le_antisymm ((hle ⟨p, hp'⟩).trans h.le) zero_le)⟩

variable (A : TopRep.{u} ℤ G) [DiscreteTopology A]
  (hA : Continuous (fun t : G × A ↦ A.ρ t.1 t.2))

include hp hH hi hA

/-- Restriction to a closed subgroup of index prime to p detects every p-primary
class of positive degree. -/
theorem eq_zero_of_restriction_of_primeToIndex (n : ℕ)
    (x : continuousCohomology (n + 1) A)
    (hx : x ∈ primaryComponent (continuousCohomology (n + 1) A) p)
    (hres : subgroupRestriction H A (n + 1) x = 0) : x = 0 := by
  obtain ⟨U, hu, he⟩ := exists_open_restriction_eq_zero A hA H hH n x hres
  have := U.toSubgroup.quotient_finite_of_isOpen U.isOpen'
  have : U.toSubgroup.FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
  have hd := index_smul_eq_zero_of_restriction U.toSubgroup A hA U.isClosed _ x he
  obtain ⟨r, hr⟩ := mem_primaryComponent.mp hx
  have hc := (hp.coprime_iff_not_dvd.mpr (not_dvd_index_of_overgroup hp H hi U hu)).pow_left r
  have hdiv := Nat.dvd_gcd (addOrderOf_dvd_of_nsmul_eq_zero hr)
    (addOrderOf_dvd_of_nsmul_eq_zero hd)
  rw [hc.gcd_eq_one] at hdiv
  have h := addOrderOf_dvd_iff_nsmul_eq_zero.mp hdiv
  rwa [one_smul] at h

/-- The restriction map is injective on the p-primary component. -/
theorem subgroupRestriction_injOn_primary (n : ℕ) :
    Set.InjOn (subgroupRestriction H A (n + 1))
      (primaryComponent (continuousCohomology (n + 1) A) p : Set _) := by
  intro x hx y hy he
  apply sub_eq_zero.mp
  exact eq_zero_of_restriction_of_primeToIndex hp H hH hi A hA n (x - y)
    ((primaryComponent _ p).sub_mem hx hy) (by rw [map_sub, he, sub_self])

/-- Primary vanishing in the subgroup implies primary vanishing in the ambient group. -/
theorem primaryComponent_eq_bot_of_primeToIndex (n : ℕ)
    (h : primaryComponent (continuousCohomology (n + 1) (res H.subtype A)) p = ⊥) :
    primaryComponent (continuousCohomology (n + 1) A) p = ⊥ := by
  apply primaryComponent_eq_bot_iff.mpr
  intro x hx
  apply eq_zero_of_restriction_of_primeToIndex hp H hH hi A hA n x
    (mem_primaryComponent.mpr ⟨1, by rwa [pow_one]⟩)
  exact primaryComponent_eq_bot_iff.mp h _ (by rw [← map_nsmul, hx, map_zero])

end ContinuousCohomology
