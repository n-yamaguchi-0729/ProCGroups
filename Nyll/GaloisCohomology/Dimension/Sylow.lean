/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.GaloisCohomology.Dimension.PrimeToIndexDimension
public import Nyll.ProCGroups.Profinite.Sylow

/-!
# Computing cohomological dimension on Sylow subgroups

For a profinite Sylow subgroup restriction detects primary classes. Since
this subgroup is pro-p, its full dimension is detected by one trivial
coefficient module. See Ribes–Zalesskii, Corollary 7.3.3.
-/

@[expose] public section

noncomputable section
universe u
open CategoryTheory TopRep AddCommGroup

namespace ContinuousCohomology

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

open ProCGroups ProCGroups.ProC ClassFieldTower.Cohomology

variable [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G]

variable {p : ℕ} [Fact p.Prime]

/-- On a pro-p group the strict dimension is the strict p-dimension. -/
theorem strictDimension_eq_strictPDimension_of_proP
    (hG : HasOpenNormalBasisInClass (FiniteGroupClass.pGroup p) G) :
    strictDimension G = strictPDimension G p := by
  apply le_antisymm _ (le_iSup (fun q : Nat.Primes ↦ strictPDimension G q.val) ⟨p, Fact.out⟩)
  refine iSup_le fun q ↦ ?_
  by_cases h : q.val = p
  · rw [h]
  · have : Fact q.val.Prime := ⟨q.property⟩
    have hz := strictPDimension_eq_zero_iff.mpr
      (pDimension_eq_zero_iff.mp (pDimension_eq_zero_of_proP hG h))
    exact hz.le.trans zero_le

variable {P : Subgroup G} (hP : IsProfiniteSylow p P)

include hP

omit [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G] [IsTopologicalGroup G]
  [Fact p.Prime] in
private theorem sylow_not_mem_primeSupport :
    p ∉ (supernaturalIndex P).primeSupport :=
  fun h ↦ (primeSupport_index_subset_iff.mpr hP.index h) rfl

/-- The p-dimension does not change upon passage to a Sylow subgroup. -/
theorem pDimension_eq_sylow : pDimension G p = pDimension P p :=
  pDimension_eq_of_primeToIndex Fact.out P hP.isClosed (sylow_not_mem_primeSupport hP)

/-- The strict p-dimension does not change upon passage to a Sylow subgroup. -/
theorem strictPDimension_eq_sylow : strictPDimension G p = strictPDimension P p :=
  strictPDimension_eq_of_primeToIndex Fact.out P hP.isClosed (sylow_not_mem_primeSupport hP)

/-- The ordinary dimension of a Sylow subgroup computes the ambient p-dimension. -/
theorem pDimension_eq_dimension_sylow : pDimension G p = dimension P := by
  have : CompactSpace P := hP.isClosed.isClosedEmbedding_subtypeVal.compactSpace
  exact (pDimension_eq_sylow hP).trans (dimension_eq_pDimension_of_proP hP.proP).symm

/-- Strict dimension on a Sylow subgroup computes the ambient strict p-dimension. -/
theorem strictPDimension_eq_strictDimension_sylow :
    strictPDimension G p = strictDimension P := by
  have : CompactSpace P := hP.isClosed.isClosedEmbedding_subtypeVal.compactSpace
  exact (strictPDimension_eq_sylow hP).trans
    (strictDimension_eq_strictPDimension_of_proP hP.proP).symm

/-- A single group with trivial coefficients on a Sylow subgroup detects
the p-dimension of an arbitrary profinite group. -/
theorem pDimension_le_iff_sylow_trivial (n : ℕ) :
    pDimension G p ≤ n ↔ ∀ x : continuousCohomology (n + 1)
      (trivialIntegralZModPLifted p P), x = 0 := by
  have : CompactSpace P := hP.isClosed.isClosedEmbedding_subtypeVal.compactSpace
  rw [pDimension_eq_sylow hP, pDimension_le_iff_trivial_of_proP hP.proP]

end ContinuousCohomology
