/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.GaloisCohomology.Dimension.Projectivity.FreeCriterion
public import Nyll.ProCGroups.FreeProC.WeakLifting.MaximalQuotients
public import Nyll.ProCGroups.ProC.MaximalQuotients.ResidualUniversalProperty

/-!
# Freeness of the maximal pro-p quotient

The maximal quotient detects weak lifting for covers of pro-p groups.
For a pro-p group this restricted lifting property already implies
freeness, since every extension by a pro-p kernel is pro-p.
-/

@[expose] public section

namespace ContinuousCohomology

open ProCGroups ProCGroups.ProC ProCGroups.Categorical
open FreeProC.Characterization FreeProC.Characterization.EpimorphismClass FiniteGroupClass

universe u

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G] {p : ℕ} [Fact p.Prime]

/-- A bound at p suffices to lift through arbitrary pro-p epimorphisms. -/
theorem proP_lifting_of_pDimension_le_one (hd : pDimension G p ≤ 1) :
    HasWeakLiftingProperty G (proC (pGroup p)) := by
  intro E _ _ _ _ _ _ B _ _ _ _ _ _ α hα he φ _
  have hk := he.1.of_isClosed_subgroup (pGroup p).isomClosed (pGroup_subgroupClosed p)
    α.toMonoidHom.ker (ContinuousMonoidHom.isClosed_ker α)
  exact exists_lift_of_pro_p_kernel hd α hα hk φ

/-- For pro-p groups projectivity among pro-p groups already implies
freeness, hence absolute projectivity. -/
theorem isFreeProP_iff_proP_lifting (hG : HasPGroupOpenNormalBasis p G) :
    IsFreeProP G p ↔ HasWeakLiftingProperty G (proC (pGroup p)) := by
  refine ⟨fun h ↦ proP_lifting_of_pDimension_le_one h.pDimension_le_one, ?_⟩
  intro h
  rw [isFreeProP_iff_pDimension_le_one hG, pDimension_le_one_iff_splits_pro_p]
  intro E _ _ _ _ _ _ α hα hk
  have e := ContinuousMonoidHom.quotientContinuousMulEquivOfSurjective α hα rfl
  have hE : HasPGroupOpenNormalBasis p E :=
    HasOpenNormalBasisInClass.extension (pGroup p).isomClosed (pGroup_formation p).quotientClosed
      (pGroup_extensionClosed p) _ (ContinuousMonoidHom.isClosed_ker α) hk
      (HasOpenNormalBasisInClass.ofContinuousMulEquiv hG e.symm)
  exact h α hα ⟨hE, hG⟩ (ContinuousMonoidHom.id G) Function.surjective_id

omit [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G] in
/-- The maximal pro-p quotient is free precisely when all embedding
problems of the original group with pro-p covering group are weakly solvable. -/
theorem isFreeProP_maximalQuotient_iff
    {Q : Type u} [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q]
    [CompactSpace Q] [T2Space Q] [TotallyDisconnectedSpace Q] {π : G →* Q}
    (hπ : IsMaximalProCQuotient (pGroup p) π) :
    IsFreeProP Q p ↔ HasWeakLiftingProperty G (proC (pGroup p)) :=
  (isFreeProP_iff_proP_lifting hπ.hasOpenNormalBasisInClass).trans hπ.weakLifting_iff

attribute [local instance] proCResidualCore_isClosed residualQuotient_totallyDisconnectedSpace

/-- The bound on the p-dimension alone suffices for the maximal pro-p
quotient to have a free pro-p basis. -/
theorem isFreeProP_residualQuotient_of_pDimension_le_one (hd : pDimension G p ≤ 1) :
    IsFreeProP (G ⧸ proCResidualCore (pGroup p) G) p :=
  (isFreeProP_maximalQuotient_iff
    (isMaximalProCQuotient_residualCore (pGroup_formation p) (pGroup_hereditary p))).mpr
    (proP_lifting_of_pDimension_le_one hd)

/-- **Ribes–Zalesskii, Proposition 7.7.7.** The maximal pro-p quotient
of a projective profinite group is a free pro-p group for every prime p. -/
theorem isFreeProP_residualQuotient_of_projective
    (h : HasWeakLiftingProperty G (proC allFinite)) (p : ℕ) [Fact p.Prime] :
    IsFreeProP (G ⧸ proCResidualCore (pGroup p) G) p := by
  rw [← dimension_le_one_iff_projective] at h
  exact isFreeProP_residualQuotient_of_pDimension_le_one
    ((le_iSup (fun q : Nat.Primes ↦ pDimension G q.val) ⟨p, Fact.out⟩).trans h)

end ContinuousCohomology
