/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.FreeProC.Construction
public import Nyll.ProCGroups.ProP.MinimalEpimorphism
public import Nyll.ProCGroups.FiniteGeneration.OpenSubgroups
public import Nyll.ProCGroups.ReidemeisterSchreier.Profinite.OpenSubgroups.BasisFiniteRank
public import Nyll.ProCGroups.ProC.Subgroups.Closed
public import Nyll.ProCGroups.Topologies.ContinuousMulEquiv
public import Nyll.ProCGroups.ProP.ProPNormalFrattiniDetection

/-!
# Recovering a free pro-p source from the Schreier rank formula

The existing Schreier basis theorem gives the exact rank of every open subgroup of the
constructed finite free source. Equality with the target's open-subgroup ranks makes each
restricted epimorphism a Frattini cover. Finite p-group quotients then detect that the
original kernel is trivial.

The resulting source is constructed, not postulated. Application to a curve still requires
the rank formula for its actual pro-p open subgroups.
-/

@[expose] public section

noncomputable section

namespace ClassFieldTower.ProP

open ProCGroups ProCGroups.FreeProC ProCGroups.Generation ProCGroups.FiniteGeneration

universe u

variable {p : ℕ} [Fact p.Prime]

/-- The actual finite-rank free pro-p source satisfies the exact Schreier formula. -/
theorem freeProP_openSubgroup_generatorRank
    (sourceData : EpimorphicallyFreeProCGroupOnConvergingSetData.{u, u}
      (FiniteGroupClass.pGroup p))
    {d : ℕ} (hbasis : Cardinal.mk sourceData.basis = d)
    (U : OpenSubgroup sourceData.carrier) :
    topologicalGeneratorRank (U : Subgroup sourceData.carrier) =
      _root_.ReidemeisterSchreier.Schreier.rankTransform d
        (U : Subgroup sourceData.carrier).index := by
  classical
  let eBasis : sourceData.basis ≃ Fin d :=
    Classical.choice (Cardinal.mk_eq_nat_iff.mp hbasis)
  let : Finite sourceData.basis := Finite.of_injective eBasis eBasis.injective
  have hcard : Nat.card sourceData.basis = d := by
    change (Cardinal.mk sourceData.basis).toNat = d
    rw [hbasis, Cardinal.toNat_natCast]
  have hcyc : ∃ (A : Type u) (_ : Group A) (_ : Finite A),
      FiniteGroupClass.pGroup p A ∧ IsCyclic A ∧ Nontrivial A := by
    refine ⟨ULift.{u} (Multiplicative (ZMod p)), inferInstance, inferInstance,
      ⟨inferInstance, ?_⟩, ?_, inferInstance⟩
    · exact IsPGroup.of_card (n := 1) (by
        simp only [Nat.card_eq_fintype_card, Fintype.card_ulift,
          Fintype.card_multiplicative, ZMod.card, pow_one])
    · exact (MulEquiv.ulift (α := Multiplicative (ZMod p))).isCyclic.mpr inferInstance
  let hVar : FiniteGroupClass.Variety (FiniteGroupClass.pGroup p) :=
    { subgroupClosed := (FiniteGroupClass.pGroup_hereditary p).subgroupClosed
      quotientClosed := (FiniteGroupClass.pGroup_formation p).quotientClosed
      finiteProductClosed := (FiniteGroupClass.pGroup_formation p).finiteProductClosed }
  obtain ⟨sourceU, ⟨eU⟩, hUcard⟩ :=
    _root_.ReidemeisterSchreier.Profinite.exists_basis_openSubgroup_of_extensionClosed_finiteRank
      (FiniteGroupClass.pGroup p) hVar (FiniteGroupClass.pGroup_formation p).isomClosed
      (FiniteGroupClass.pGroup_extensionClosed p) hcyc sourceData.isEpimorphicallyFree U
  let eUIndex : sourceU.basis ≃ Fin
      (_root_.ReidemeisterSchreier.Schreier.rankTransform (Nat.card sourceData.basis)
        (Nat.card (sourceData.carrier ⧸ (U : Subgroup sourceData.carrier)))) :=
    Classical.choice (Cardinal.mk_eq_nat_iff.mp hUcard)
  let : Finite sourceU.basis := Finite.of_injective eUIndex eUIndex.injective
  have hUr : topologicalRank (U : Subgroup sourceData.carrier) =
      (_root_.ReidemeisterSchreier.Schreier.rankTransform d
        (U : Subgroup sourceData.carrier).index : Cardinal) := by
    calc
      topologicalRank (U : Subgroup sourceData.carrier) =
          topologicalRank sourceU.carrier :=
        (topologicalRank_eq_of_continuousMulEquiv eU).symm
      _ = Cardinal.mk sourceU.basis :=
        (basisCard_eq_topologicalRank_of_finiteBasis (FiniteGroupClass.pGroup p)
          (FiniteGroupClass.pGroup_formation p).quotientClosed hcyc sourceU).symm
      _ = _ := by simpa only [hcard, Subgroup.index] using hUcard
  change (topologicalRank (U : Subgroup sourceData.carrier)).toNat = _
  rw [hUr, Cardinal.toNat_natCast]

/-- Exact Schreier ranks for all open normal subgroups construct a finite free pro-p source
topologically isomorphic to the original group. No presentation or H² input is assumed. -/
theorem exists_freeProPSource_of_openNormal_schreier_generatorRank
    {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G]
    (hG : ProC.HasPGroupOpenNormalBasis p G)
    (hfg : TopologicallyFinitelyGenerated G)
    (hschreier : ∀ U : OpenNormalSubgroup G,
      topologicalGeneratorRank U.toSubgroup =
        _root_.ReidemeisterSchreier.Schreier.rankTransform (topologicalGeneratorRank G)
          U.toSubgroup.index) :
    ∃ sourceData : EpimorphicallyFreeProCGroupOnConvergingSetData.{u, u}
        (FiniteGroupClass.pGroup p),
      Cardinal.mk sourceData.basis = topologicalGeneratorRank G ∧
        Nonempty (sourceData.carrier ≃ₜ* G) := by
  classical
  let d : ℕ := topologicalGeneratorRank G
  have hrank_lt : topologicalRank G < Cardinal.aleph0 := by
    obtain ⟨S, hS⟩ := hfg
    exact (topologicalRank_le_mk_of_topologicallyGenerates hS).trans_lt
      (Cardinal.mk_lt_aleph0_iff.mpr inferInstance)
  have hd : topologicalRank G = (d : Cardinal) :=
    (Cardinal.cast_toNat_of_lt_aleph0 hrank_lt).symm
  have hAt : TopologicallyGeneratedByAtMost d G :=
    topologicallyGeneratedByAtMost_of_topologicalRank_eq_nat hd
  let source : EpimorphicallyFreeProCGroupOnConvergingSetData.{u, u}
      (FiniteGroupClass.pGroup p) :=
    finiteFreeProCSource (FiniteGroupClass.pGroup p)
      (FiniteGroupClass.pGroup_formation p) (FiniteGroupClass.pGroup_hereditary p)
      (ULift.{u} (Fin d))
  have hbasis : Cardinal.mk source.basis = d := by
    change Cardinal.mk (ULift.{u} (Fin d)) = d
    simp only [Cardinal.mk_fintype, Fintype.card_ulift, Fintype.card_fin]
  let eBasis : source.basis ≃ Fin d :=
    Classical.choice (Cardinal.mk_eq_nat_iff.mp hbasis)
  let : Fintype source.basis := Fintype.ofEquiv (Fin d) eBasis.symm
  have hfgF : TopologicallyFinitelyGenerated source.carrier := by
    refine ⟨Finset.univ.image source.inclusion, ?_⟩
    simpa only [Finset.coe_image, Finset.coe_univ, Set.image_univ] using
      source.isEpimorphicallyFree.generates_range
  obtain ⟨f, hf⟩ := exists_finiteFreeProCSource_surjection
    (FiniteGroupClass.pGroup p) (FiniteGroupClass.pGroup_formation p)
    (FiniteGroupClass.pGroup_hereditary p) hG hAt
  have hF : ProC.HasPGroupOpenNormalBasis p source.carrier :=
    source.isEpimorphicallyFree.hasOpenNormalBasisInClass
  have hfinj : Function.Injective f := by
    apply f.toMonoidHom.ker_eq_bot_iff.mp
    apply normalSubgroup_eq_bot_of_le_openNormal_frattini hF f.toMonoidHom.ker
    intro U hkerU
    let W : OpenNormalSubgroup G :=
      ProC.OpenNormalSubgroup.map f
        (ProCGroups.ContinuousMonoidHom.isOpenMap_of_surjective_compact_t2 f hf) hf U
    let : CompactSpace (U : Subgroup source.carrier) :=
      isCompact_iff_compactSpace.mp U.toOpenSubgroup.isClosed.isCompact
    let : CompactSpace (W : Subgroup G) :=
      isCompact_iff_compactSpace.mp W.toOpenSubgroup.isClosed.isCompact
    let fU : (U : Subgroup source.carrier) →ₜ* (W : Subgroup G) :=
      { toMonoidHom :=
          { toFun := fun a => ⟨f a.val, ⟨a.val, a.property, rfl⟩⟩
            map_one' := Subtype.ext f.map_one
            map_mul' := fun a b => Subtype.ext (f.map_mul a.val b.val) }
        continuous_toFun :=
          (f.continuous_toFun.comp continuous_subtypeVal).subtype_mk _ }
    have hfU : Function.Surjective fU := by
      intro y
      obtain ⟨a, ha, heq⟩ := y.property
      exact ⟨⟨a, ha⟩, Subtype.ext heq⟩
    have hU : ProC.HasPGroupOpenNormalBasis p (U : Subgroup source.carrier) :=
      ProC.HasOpenNormalBasisInClass.of_isClosed_subgroup
        (FiniteGroupClass.pGroup_formation p).isomClosed
        (FiniteGroupClass.pGroup_hereditary p).subgroupClosed hF _ U.toOpenSubgroup.isClosed
    have hW : ProC.HasPGroupOpenNormalBasis p (W : Subgroup G) :=
      ProC.HasOpenNormalBasisInClass.of_isClosed_subgroup
        (FiniteGroupClass.pGroup_formation p).isomClosed
        (FiniteGroupClass.pGroup_hereditary p).subgroupClosed hG _ W.toOpenSubgroup.isClosed
    have hindex : (W : Subgroup G).index = (U : Subgroup source.carrier).index :=
      (U : Subgroup source.carrier).index_map_eq hf hkerU
    have hrank : topologicalGeneratorRank (U : Subgroup source.carrier) =
        topologicalGeneratorRank (W : Subgroup G) := by
      rw [freeProP_openSubgroup_generatorRank source hbasis U.toOpenSubgroup,
        hschreier W, hindex]
    have hmin := ker_le_closedPowerCommutator_of_generatorRank_eq p hU hW
      (topologicallyFinitelyGenerated_openSubgroup hfgF U.toOpenSubgroup)
      (topologicallyFinitelyGenerated_openSubgroup hfg W.toOpenSubgroup) fU hfU hrank
    intro a ha
    refine ⟨⟨a, hkerU ha⟩, ?_, rfl⟩
    apply hmin
    apply Subtype.ext
    exact ha
  exact ⟨source, hbasis, ⟨ProCGroups.ContinuousMulEquiv.ofBijectiveCompactToT2
    f.toMonoidHom f.continuous_toFun ⟨hfinj, hf⟩⟩⟩

end ClassFieldTower.ProP
