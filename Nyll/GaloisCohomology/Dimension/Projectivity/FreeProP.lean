/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.GaloisCohomology.Dimension.Projectivity.FrattiniRigidity
public import Nyll.GaloisCohomology.Dimension.PrimeSupport
public import Nyll.ProCGroups.FreeProC.WeakLifting.ProPFrattiniCovers
public import Nyll.ProCGroups.FreeProC.RankCriteria.BasisTransport
public import Nyll.ProCGroups.ProC.Subgroups.Closed

/-!
# Freeness of pro-p groups of dimension at most one

The minimal free presentation on independent prime quotients becomes
an isomorphism by the rigidity of Frattini covers. Conversely a free
basis splits every extension with pro-p kernel.
-/

@[expose] public section

namespace ContinuousCohomology

open ProCGroups ProCGroups.ProC ProCGroups.Categorical
open FreeProC.Characterization FreeProC.Characterization.EpimorphismClass FiniteGroupClass

universe u

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G] {p : ℕ} [Fact p.Prime]

open FreeProC NormalSubgroups

/-- A pro-p group is free if it has a free basis converging to one.
The index type can be empty, finite, or infinite. -/
def IsFreeProP (G : Type u) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G] (p : ℕ) [Fact p.Prime] : Prop :=
  ∃ (X : Type u) (ι : X → G),
    IsEpimorphicallyFreeProCGroupOnConvergingSet (C := pGroup p) X G ι

/-- A free pro-p group has a basis of open normal subgroups with p-group quotient. -/
theorem IsFreeProP.proP (h : IsFreeProP G p) : HasPGroupOpenNormalBasis p G := by
  obtain ⟨_, _, hι⟩ := h
  exact hι.hasOpenNormalBasisInClass

/-- A free basis gives the required sections since an extension of
a pro-p group by a pro-p group is again pro-p. -/
theorem IsFreeProP.pDimension_le_one (h : IsFreeProP G p) : pDimension G p ≤ 1 := by
  obtain ⟨_, _, hι⟩ := h
  apply pDimension_le_one_iff_splits_pro_p.mpr
  intro E _ _ _ _ _ _ α hα hk
  have e := ContinuousMonoidHom.quotientContinuousMulEquivOfSurjective α hα rfl
  have hE : HasPGroupOpenNormalBasis p E :=
    HasOpenNormalBasisInClass.extension (pGroup p).isomClosed (pGroup_formation p).quotientClosed
      (pGroup_extensionClosed p) _ (ContinuousMonoidHom.isClosed_ker α) hk
      (hι.hasOpenNormalBasisInClass.ofContinuousMulEquiv e.symm)
  exact hι.exists_lift_along_epimorphism (pGroup_variety p) hE α hα (ContinuousMonoidHom.id G)

/-- The cohomological bound supplies an actual free basis on the
chosen family of independent quotients of order p. -/
theorem exists_free_basis_of_dimension_le_one (hG : HasPGroupOpenNormalBasis p G)
    (hd : dimension G ≤ 1) :
    ∃ ι : simpleBasis (Multiplicative (ZMod p)) G → G,
      IsEpimorphicallyFreeProCGroupOnConvergingSet (C := pGroup p)
        (simpleBasis (Multiplicative (ZMod p)) G) G ι := by
  obtain ⟨f, hf, hk⟩ := exists_free_proP_frattini_cover hG
  let e := ContinuousMulEquiv.ofBijectiveCompactToT2 f.toMonoidHom f.continuous
    (bijective_of_frattini_cover hd f hf hk)
  have hι := freeOnSet_isFree (pGroup_formation p) (simpleBasis (Multiplicative (ZMod p)) G)
  exact ⟨_, hι.transport e⟩

/-- **Ribes–Zalesskii, Theorem 7.7.4.** A pro-p group of arbitrary
rank is free precisely when its cohomological dimension is at most one. -/
theorem isFreeProP_iff_dimension_le_one (hG : HasPGroupOpenNormalBasis p G) :
    IsFreeProP G p ↔ dimension G ≤ 1 := by
  constructor
  · intro h
    rw [dimension_eq_pDimension_of_proP hG]
    exact h.pDimension_le_one
  intro hd
  obtain ⟨ι, hι⟩ := exists_free_basis_of_dimension_le_one hG hd
  exact ⟨_, ι, hι⟩

end ContinuousCohomology
