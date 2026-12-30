/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.Abelian.SigmaFormationQuotient
public import Nyll.ProCGroups.Abelian.SubgroupCommutator

/-!
# The actual mixed quotient exact sequence

The closed commutator of the mixed quotient is canonically the maximal abelian pro-Σ
quotient of the original closed commutator. Its inclusion is the kernel of the surjection to
the full original abelianization.
-/

@[expose] public section

noncomputable section

namespace ProCGroups.Abelian.MixedAbelianProSigma

universe u

variable (sigma : Set ℕ)
variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G]

/-- The mixed quotient projection as a continuous homomorphism. -/
def mk : G →ₜ* Quotient (G := G) sigma :=
  ⟨QuotientGroup.mk' (kernel sigma G), QuotientGroup.continuous_mk⟩

/-- Restriction of the projection to the two actual closed commutators. -/
def derivedMk : Subgroup.closedCommutator G →ₜ*
    Subgroup.closedCommutator (Quotient (G := G) sigma) :=
  MixedAbelianProP.derivedMap (mk sigma)

omit [T2Space G] in
/-- The restricted kernel is precisely the abelian pro-Σ kernel on the commutator. -/
theorem derivedMk_eq_one_iff (x : Subgroup.closedCommutator G) :
    derivedMk sigma x = 1 ↔
      AbelianProSigmaQuotient.mk sigma (Subgroup.closedCommutator G) x = 1 := by
  rw [Subtype.ext_iff]
  change (x.val : G ⧸ kernel sigma G) = 1 ↔ _
  rw [QuotientGroup.eq_one_iff (N := kernel sigma G) (x : G)]
  change x.val ∈ (derivedResidual sigma G).map (Subgroup.closedCommutator G).subtype ↔ _
  constructor
  · rintro ⟨y, hy, hxy⟩
    have heq : y = x := Subtype.ext hxy
    subst y
    exact (QuotientGroup.eq_one_iff _).mpr hy
  · intro hx
    refine ⟨x, ?_, rfl⟩
    change TopologicalAbelianization.mk (Subgroup.closedCommutator G) x ∈
      ProC.proCResidualCore (FiniteGroupClass.sigmaGroup sigma)
        (TopologicalAbelianization (Subgroup.closedCommutator G))
    exact (QuotientGroup.eq_one_iff _).mp hx

/-- The original commutator projection descends through its actual two quotient stages. -/
noncomputable def derivedAbelianMap :
    AbelianProSigmaQuotient sigma (Subgroup.closedCommutator G) →ₜ*
      Subgroup.closedCommutator (Quotient (G := G) sigma) := by
  let D := Subgroup.closedCommutator G
  let R := ProC.proCResidualCore (FiniteGroupClass.sigmaGroup sigma)
    (TopologicalAbelianization D)
  have hk : Subgroup.closedCommutator D ≤ (derivedMk sigma).toMonoidHom.ker := by
    intro x hx
    apply (derivedMk_eq_one_iff sigma x).mpr
    change QuotientGroup.mk' R (TopologicalAbelianization.mk D x) = 1
    rw [TopologicalAbelianization.mk_eq_one_iff.mpr hx, map_one]
  let a := QuotientGroup.liftₜ (Subgroup.closedCommutator D) (derivedMk sigma) hk
  have hr : R ≤ a.toMonoidHom.ker := by
    intro x hx
    obtain ⟨y, rfl⟩ := TopologicalAbelianization.surjective_mk D x
    apply (derivedMk_eq_one_iff sigma y).mpr
    exact (QuotientGroup.eq_one_iff _).mpr hx
  exact QuotientGroup.liftₜ R a hr

omit [T2Space G] in
/-- The descended map is still the original quotient projection on representatives. -/
@[simp] theorem derivedAbelianMap_apply_mk (x : Subgroup.closedCommutator G) :
    derivedAbelianMap sigma
        (AbelianProSigmaQuotient.mk sigma (Subgroup.closedCommutator G) x) =
      derivedMk sigma x := rfl

/-- The commutator term in the mixed exact sequence, with its original topology. -/
noncomputable def derivedAbelianEquiv :
    AbelianProSigmaQuotient sigma (Subgroup.closedCommutator G) ≃ₜ*
      Subgroup.closedCommutator (Quotient (G := G) sigma) := by
  let : CompactSpace (Subgroup.closedCommutator G) :=
    (Subgroup.isClosed_closedCommutator G).isClosedEmbedding_subtypeVal.compactSpace
  let f := derivedAbelianMap (G := G) sigma
  refine ContinuousMulEquiv.ofBijectiveCompactToT2 f.toMonoidHom f.continuous ⟨?_, ?_⟩
  · apply f.toMonoidHom.ker_eq_bot_iff.mp
    apply (Subgroup.eq_bot_iff_forall _).mpr
    intro a ha
    obtain ⟨x, rfl⟩ := AbelianProSigmaQuotient.surjective_mk sigma
      (Subgroup.closedCommutator G) a
    exact (derivedMk_eq_one_iff sigma x).mp ha
  · intro y
    obtain ⟨x, rfl⟩ := derivedMap_surjective (mk (G := G) sigma)
      (QuotientGroup.mk'_surjective (kernel sigma G)) y
    exact ⟨AbelianProSigmaQuotient.mk sigma (Subgroup.closedCommutator G) x, rfl⟩

/-- The topological isomorphism retains the canonical representatives. -/
@[simp] theorem derivedAbelianEquiv_apply_mk (x : Subgroup.closedCommutator G) :
    derivedAbelianEquiv sigma
        (AbelianProSigmaQuotient.mk sigma (Subgroup.closedCommutator G) x) =
      derivedMk sigma x := rfl

/-- The full abelian quotient survives the mixed quotient without a prime restriction. -/
def toAbelianization : Quotient (G := G) sigma →ₜ* TopologicalAbelianization G :=
  QuotientGroup.liftₜ (kernel sigma G) (TopologicalAbelianization.mkₜ G) (by
    rw [TopologicalAbelianization.ker_mk]
    exact kernel_le_closedCommutator sigma)

omit [T2Space G] in
/-- The right-hand map in the mixed exact sequence is surjective. -/
theorem toAbelianization_surjective : Function.Surjective (toAbelianization (G := G) sigma) := by
  intro a
  obtain ⟨g, rfl⟩ := TopologicalAbelianization.surjective_mk G a
  exact ⟨mk sigma g, rfl⟩

/-- Exactness: the kernel is exactly the closed commutator identified above. -/
theorem ker_toAbelianization :
    (toAbelianization (G := G) sigma).toMonoidHom.ker =
      Subgroup.closedCommutator (Quotient (G := G) sigma) := by
  have hk : kernel sigma G ≤ (TopologicalAbelianization.mk G).ker := by
    rw [TopologicalAbelianization.ker_mk]
    exact kernel_le_closedCommutator sigma
  change (QuotientGroup.lift (kernel sigma G) (TopologicalAbelianization.mk G) hk).ker = _
  rw [QuotientGroup.ker_lift, TopologicalAbelianization.ker_mk]
  have htop : (⊤ : Subgroup G).map (mk (G := G) sigma).toMonoidHom = ⊤ := by
    rw [Subgroup.map_top, MonoidHom.range_eq_top]
    exact QuotientGroup.mk'_surjective (kernel sigma G)
  exact FiniteStepSolvableQuotients.map_closedCommutator_eq_of_map_eq
    (f := mk sigma) htop htop
    ((mk sigma).continuous.isClosedMap _ (Subgroup.isClosed_closedCommutator G))

variable [TotallyDisconnectedSpace G]

/-- For all primes, the mixed kernel is exactly the second closed derived subgroup. -/
theorem kernel_univ_eq_secondDerived :
    kernel Set.univ G = FiniteStepSolvableQuotients.topDerivedTop G 2 := by
  let D := Subgroup.closedCommutator G
  let A := TopologicalAbelianization D
  let : CompactSpace D :=
    (Subgroup.isClosed_closedCommutator G).isClosedEmbedding_subtypeVal.compactSpace
  let : TotallyDisconnectedSpace A :=
    totallyDisconnectedSpace_quotient_closedNormal
      (Subgroup.closedCommutator D) (Subgroup.isClosed_closedCommutator D)
  have hpro : ProC.HasOpenNormalBasisInClass (FiniteGroupClass.sigmaGroup Set.univ) A :=
    ProC.hasOpenNormalBasisInClass_allFinite.mono (fun hQ =>
      ⟨hQ, fun q _ hq => (hq (Set.mem_univ q)).elim⟩)
  have hR : ProC.proCResidualCore (FiniteGroupClass.sigmaGroup Set.univ) A = ⊥ := by
    apply le_antisymm ?_ bot_le
    intro a ha
    apply Subgroup.mem_bot.mpr
    exact ProC.proCResidualCore_le_ker_of_continuousMonoidHom_to_proC
      (FiniteGroupClass.sigmaGroup_fullFormation Set.univ).hereditary
      (ContinuousMonoidHom.id A) hpro ha
  change ((ProC.proCResidualCore (FiniteGroupClass.sigmaGroup Set.univ) A).comap
    (TopologicalAbelianization.mk D)).map D.subtype = _
  rw [hR]
  change (TopologicalAbelianization.mk D).ker.map D.subtype = _
  rw [TopologicalAbelianization.ker_mk]
  exact map_closedCommutator_subtype D (Subgroup.isClosed_closedCommutator G)

end ProCGroups.Abelian.MixedAbelianProSigma
