/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.GaloisCohomology.Dimension.ExponentVanishing
public import Nyll.GaloisCohomology.Dimension.FinitePreimage

/-!
# Removing the p-part of annihilators

An exponent of a finite coefficient module also annihilates its cohomology.
If the cohomology of p-killed coefficients vanishes, the p-factors can be
removed one by one. Passage to a finite submodule gives a classwise version.
-/

@[expose] public section

noncomputable section
universe u
open CategoryTheory TopRep AddCommGroup

namespace ContinuousCohomology

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

variable {p i : ℕ} (hp : p.Prime) (h : VanishesOnExponent G p i)
  (A : TopRep.{u} ℤ G) [DiscreteTopology A] (hA : Continuous (fun t : G × A ↦ A.ρ t.1 t.2))

include hp h hA

/-- A bounded exponent can be replaced on cohomology by an exponent prime to p. -/
theorem VanishesOnExponent.exists_primeTo_exponent [LocallyCompactSpace G]
    (m : ℕ) (hm : 0 < m) (he : ∀ a : A, m • a = 0) :
    ∃ q : ℕ, ¬p ∣ q ∧ ∀ x : continuousCohomology i A, q • x = 0 := by
  induction m using Nat.strong_induction_on generalizing A with
  | ind m ih =>
    by_cases hd : p ∣ m
    · obtain ⟨r, rfl⟩ := hd
      have hr : 0 < r := Nat.pos_of_mul_pos_left hm
      have hlt : r < p * r := by
        simpa only [one_mul] using Nat.mul_lt_mul_of_pos_right hp.one_lt hr
      let f := p • (𝟙 A : A ⟶ A)
      have hI := invariantSubmoduleTopRep_action_continuous ℤ G A _
        (coefficientMapRange_invariant ℤ G A A f) hA
      obtain ⟨q, hq, hqI⟩ := ih r hlt (coefficientImage f) hI hr (nsmul_image_eq_zero A p he)
      refine ⟨q, hq, fun x ↦ h.eq_zero_of_projection A hA _ ?_⟩
      let φ := map (ContinuousMonoidHom.id G) (coefficientImageProjection f) i
      exact (map_nsmul φ.hom q x).trans (hqI (φ x))
    · exact ⟨m, hd, nsmul_continuousCohomology_eq_zero_of_coefficients A m he i⟩

/-- Testing p-killed modules detects primary vanishing for all discrete torsion modules. -/
theorem VanishesOnExponent.primaryComponent_eq_bot [CompactSpace G] (ht : IsAddTorsion A) :
    primaryComponent (continuousCohomology i A) p = ⊥ := by
  apply primaryComponent_eq_bot_of_annihilators hp
  intro x
  obtain ⟨B, j, hfin, hdisc, hB, _, y, rfl⟩ := exists_finite_preimage hA ht i x
  obtain ⟨q, hq, hy⟩ := h.exists_primeTo_exponent hp B hB (Nat.card B) Nat.card_pos
    (fun b ↦ addOrderOf_dvd_iff_nsmul_eq_zero.mp (addOrderOf_dvd_natCard b))
  let φ := map (ContinuousMonoidHom.id G) j i
  exact ⟨q, hq, (map_nsmul φ.hom q y).symm.trans
    ((congrArg φ (hy y)).trans (map_zero φ.hom))⟩

omit h hA in
/-- A dimension bound is detected by modules of exponent dividing p. -/
theorem pDimension_le_iff_vanishesOnExponent [CompactSpace G] (d : ℕ∞) :
    pDimension G p ≤ d ↔ ∀ i : ℕ, d < i → VanishesOnExponent G p i := by
  constructor
  · exact fun hd _ hi ↦ vanishesOnExponent_of_pDimension_lt hp (hd.trans_lt hi)
  · intro hd
    exact (pDimension_le_iff G p d).mpr fun n hn B _ hB ht ↦
      (hd n hn).primaryComponent_eq_bot hp B hB ht

end ContinuousCohomology
