/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.FoxDifferential.Completed.Comparison.MagnusKernel
public import Nyll.ProCGroups.FoxDifferential.Completed.Continuous.Magnus.FiniteStageKernel
public import Nyll.ProCGroups.ProC.OpenNormalSubgroups.ClosedCommutator
public import Nyll.ProCGroups.FreeProC.FiniteBasis
public import Nyll.ProCGroups.FoxDifferential.Completed.Continuous.Magnus.ClosedGeneratedVector
public import Nyll.ProCGroups.Completion.ProCInteger
public import Nyll.ProCGroups.FoxDifferential.Completed.Comparison.FiniteStage
public import Nyll.ProCGroups.FoxDifferential.Completed.DifferentialModule.Identity
public import Nyll.ProCGroups.FoxDifferential.Completed.FiniteStage.Stage.Derivative.Lift
public import Nyll.ProCGroups.FoxDifferential.Completed.ProCIntegerCoefficients.Core
public import Nyll.ProCGroups.FoxDifferential.Completed.ProCIntegerCoefficients.Naturality
public import Nyll.ProCGroups.Topologies.ContinuousMonoidHom
public import Nyll.ProCGroups.Topologies.TopologicallyCharacteristicSubgroups

/-!
# Fox Differential / Completed / Continuous Magnus / Kernel Closed Commutator

This module identifies the kernel of the completed Magnus map with the closed
commutator subgroup of the presentation kernel, using the finite-stage kernel
comparison and the pro-\(C\) closed-commutator criterion.
-/

@[expose] public section

namespace CrowellExactSequence

noncomputable section

open ProCGroups.ProC
open ProCGroups.ProC.HasOpenNormalBasisInClass

universe u

variable {H : Type u} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
variable {C : ProCGroups.FiniteGroupClass.{u}}

variable [ProCGroups.FiniteGroupClass.ContainsTrivialQuotients C]

omit [ProCGroups.FiniteGroupClass.ContainsTrivialQuotients C] in
private theorem exists_word_with_zero_stage_derivative
    [CompactSpace H]
    [T2Space H]
    [TotallyDisconnectedSpace H]
    (hC : ProCGroups.FiniteGroupClass.FullFormation C)
    (sourceData : ProCGroups.FreeProC.EpimorphicallyFreeProCGroupOnConvergingSetData.{u, u} C)
    {r : Nat} (hbasis : Cardinal.mk sourceData.basis = r)
    (psi : ContinuousMonoidHom sourceData.carrier H) (hpsi : Function.Surjective psi)
    (htarget :
      HasOpenNormalBasisInClass C
        (FoxDifferential.freeProCZCCompletedFoxSemidirectClosedGeneratedTarget
          (C := C)
          (fun i : ULift.{u} (Fin r) =>
            psi (freeProCChosenULiftFamilyOfBasisCard
              (C := C) sourceData hbasis i)) : Subgroup
            (FoxDifferential.ZCCompletedFoxSemidirect
              C (ULift.{u} (Fin r)) H)))
    (n : ProfiniteKernelSubgroup psi)
    (hnD : freeProCCompletedFoxDerivativeVectorViaClosedGeneratedProCInteger
      (H := H) (C := C) sourceData hbasis psi htarget n.val = 0)
    (V₀ : OpenNormalSubgroupInClass C sourceData.carrier)
    (W₀ : OpenNormalSubgroupInClass C H)
    (hV₀W₀ : (V₀.val : Subgroup sourceData.carrier) ≤
      (W₀.val : Subgroup H).comap psi.toMonoidHom)
    (j : ProCGroups.Completion.ProCIntegerIndex C) :
    let ι := freeProCChosenULiftFamilyOfBasisCard (C := C) sourceData hbasis
    let α := (QuotientGroup.mk' (V₀.val : Subgroup sourceData.carrier)).comp (FreeGroup.lift ι)
    let β := QuotientGroup.map (V₀.val : Subgroup sourceData.carrier)
      (W₀.val : Subgroup H) psi.toMonoidHom hV₀W₀
    ∃ w, α w = QuotientGroup.mk' (V₀.val : Subgroup sourceData.carrier) n.val ∧
      FoxDifferential.foxAlgebraicStageDerivativeVector (β.comp α).ker j.modulus w = 0 := by
  classical
  let X : Type u := ULift.{u} (Fin r)
  let ι : X → sourceData.carrier :=
    freeProCChosenULiftFamilyOfBasisCard (C := C) sourceData hbasis
  let Q₀ : Type u := sourceData.carrier ⧸ (V₀.val : Subgroup sourceData.carrier)
  let K₀ : Type u := H ⧸ (W₀.val : Subgroup H)
  let : Finite Q₀ := C.finite V₀.property
  let : Finite K₀ := C.finite W₀.property
  let : DiscreteTopology K₀ :=
    QuotientGroup.discreteTopology W₀.val.toOpenSubgroup.isOpen'
  let qH₀ : H →ₜ* K₀ :=
    OpenNormalSubgroupInClass.quotientProj
      (C := C) W₀
  let α₀ : FreeGroup X →* Q₀ :=
    (QuotientGroup.mk' (V₀.val : Subgroup sourceData.carrier)).comp
      (FreeGroup.lift ι)
  let β : Q₀ →* K₀ :=
    QuotientGroup.map
      (N := (V₀.val : Subgroup sourceData.carrier))
      (M := (W₀.val : Subgroup H))
      (f := psi.toMonoidHom) hV₀W₀
  have hα₀_surj : Function.Surjective α₀ := by
    simpa [α₀, X, ι] using
      freeProCChosenULiftFamilyOfBasisCard_quotient_lift_surjective
        (C := C) sourceData hbasis V₀
  have hβ_surj : Function.Surjective β := by
    intro y
    rcases QuotientGroup.mk'_surjective (W₀.val : Subgroup H) y with ⟨h, rfl⟩
    rcases hpsi h with ⟨g, rfl⟩
    exact ⟨QuotientGroup.mk' (V₀.val : Subgroup sourceData.carrier) g, rfl⟩
  let ψstage : FreeGroup X →* K₀ := β.comp α₀
  let Nstage : Subgroup (FreeGroup X) := ψstage.ker
  let Qstage : Type u := FoxDifferential.zcFiniteStageTarget X Nstage
  let : TopologicalSpace Qstage := ⊥
  let : DiscreteTopology Qstage := ⟨rfl⟩
  let : IsTopologicalGroup Qstage := inferInstance
  have hψstage_surj : Function.Surjective ψstage := hβ_surj.comp hα₀_surj
  let e : Qstage ≃* K₀ :=
    QuotientGroup.quotientKerEquivOfSurjective ψstage hψstage_surj
  have hCstage : C Qstage :=
    hC.isomClosed ⟨e.symm⟩ W₀.property
  let eSymm : K₀ →ₜ* Qstage :=
    { toMonoidHom := e.symm.toMonoidHom
      continuous_toFun := continuous_of_discreteTopology }
  let η : H →ₜ* Qstage :=
    eSymm.comp qH₀
  have hη :
      (η : H →* Qstage).comp
          ((psi : sourceData.carrier →* H).comp (FreeGroup.lift ι)) =
        QuotientGroup.mk' Nstage := by
    apply MonoidHom.ext
    intro w
    apply e.injective
    exact e.apply_symm_apply (qH₀ (psi (FreeGroup.lift ι w)))
  let J : FoxDifferential.ZCCompletedGroupAlgebraIndex
      C Qstage :=
    (j, FoxDifferential.identityCompletedGroupAlgebraIndexInClassOfMem
      C Qstage hC.isomClosed hCstage)
  rcases exists_openNormalSubgroupInClass_eq_on_right_coset_closedGenFoxVector_proj
      (H := H) (C := C) hC.hereditary
      sourceData hbasis psi htarget η J n.val with
    ⟨Vloc, hloc⟩
  let Vfinal : OpenNormalSubgroupInClass C sourceData.carrier :=
    OpenNormalSubgroupInClass.inf
      (C := C) (G := sourceData.carrier)
      hC.melnikovFormation.formation V₀ Vloc
  let αfinal : FreeGroup X →*
      sourceData.carrier ⧸ (Vfinal.val : Subgroup sourceData.carrier) :=
    (QuotientGroup.mk' (Vfinal.val : Subgroup sourceData.carrier)).comp
      (FreeGroup.lift ι)
  have hαfinal_surj : Function.Surjective αfinal := by
    simpa [αfinal, X, ι] using
      freeProCChosenULiftFamilyOfBasisCard_quotient_lift_surjective
        (C := C) sourceData hbasis Vfinal
  rcases hαfinal_surj
      (QuotientGroup.mk' (Vfinal.val : Subgroup sourceData.carrier) n.val) with
    ⟨w, hwfinal⟩
  have hdiff : (FreeGroup.lift ι) w / n.val ∈ (Vfinal.val : Subgroup sourceData.carrier) :=
    QuotientGroup.eq_iff_div_mem.mp hwfinal
  have hdiff_loc : (FreeGroup.lift ι) w * n.val⁻¹ ∈ (Vloc.val : Subgroup sourceData.carrier) := by
    rw [← div_eq_mul_inv]
    exact hdiff.2
  refine ⟨w, QuotientGroup.eq_iff_div_mem.mpr hdiff.1, ?_⟩
  have hproj_w :
      (fun i : X =>
        FoxDifferential.zcCompletedGroupAlgebraProjection C
          Qstage J
          ((FoxDifferential.zcFreeFoxCoordinatesMap
            (X := X) C hC.hereditary η
            (freeProCCompletedFoxDerivativeVectorViaClosedGeneratedProCInteger
              (H := H) (C := C) sourceData hbasis psi htarget
              ((FreeGroup.lift ι) w))) i)) = 0 := by
    refine (hloc _ hdiff_loc).trans ?_
    funext i
    simp only [hnD, FoxDifferential.zcFreeFoxCoordinatesMap_apply, Pi.zero_apply, map_zero,
      FoxDifferential.zcCompletedGroupAlgebraProjection_zero]
  exact
    foxAlgebraicStageDerivativeVector_eq_zero_of_closedGenFoxVector_proj_eq_zero
      (H := H) (C := C) hC.melnikovFormation.formation hC.hereditary
      hC.isomClosed sourceData hbasis psi hpsi htarget
      (N := Nstage) hCstage η hη j hproj_w

omit [ProCGroups.FiniteGroupClass.ContainsTrivialQuotients C] in
/--
Concrete continuous Magnus kernel for the closed-generated completed Fox vector. It gives the
injectivity step for \(d_N : N^{\mathrm{ab}}(C) \to \mathbb{Z}_C\llbracket H\rrbracket^{r}\):
an element killed by the continuous Fox derivative vector already lies in \(\overline{[N,N]}\).
-/
theorem freeProC_closedGeneratedFoxVector_kernel_le_closedCommutator
    [CompactSpace H]
    [T2Space H]
    [TotallyDisconnectedSpace H]
    (hC : ProCGroups.FiniteGroupClass.FullFormation C)
    (sourceData : ProCGroups.FreeProC.EpimorphicallyFreeProCGroupOnConvergingSetData.{u, u} C)
    {r : Nat} (hbasis : Cardinal.mk sourceData.basis = r)
    (psi : ContinuousMonoidHom sourceData.carrier H) (hpsi : Function.Surjective psi)
    (htarget :
      HasOpenNormalBasisInClass C
        (FoxDifferential.freeProCZCCompletedFoxSemidirectClosedGeneratedTarget
          (C := C)
          (fun i : ULift.{u} (Fin r) =>
            psi (freeProCChosenULiftFamilyOfBasisCard
              (C := C) sourceData hbasis i)) : Subgroup
            (FoxDifferential.ZCCompletedFoxSemidirect
              C (ULift.{u} (Fin r)) H))) :
    ∀ n : ProfiniteKernelSubgroup psi,
      freeProCCompletedFoxDerivativeVectorViaClosedGeneratedProCInteger
          (H := H) (C := C) sourceData hbasis psi htarget n.val = 0 →
        n ∈ Subgroup.closedCommutator (ProfiniteKernelSubgroup psi) := by
  classical
  let X : Type u := ULift.{u} (Fin r)
  let ι : X → sourceData.carrier :=
    freeProCChosenULiftFamilyOfBasisCard (C := C) sourceData hbasis
  let : IsClosed
      ((ProfiniteKernelSubgroup psi : Subgroup sourceData.carrier) :
        Set sourceData.carrier) :=
    isClosed_profiniteKernelSubgroup psi
  let : CompactSpace (ProfiniteKernelSubgroup psi) :=
    (show IsClosed
        ((ProfiniteKernelSubgroup psi : Subgroup sourceData.carrier) :
          Set sourceData.carrier) from inferInstance).isClosedEmbedding_subtypeVal.compactSpace
  have hKernel : HasOpenNormalBasisInClass C (ProfiniteKernelSubgroup psi) :=
    HasOpenNormalBasisInClass.profiniteKernelSubgroup
      hC.hereditary sourceData.isEpimorphicallyFree.hasOpenNormalBasisInClass psi
  intro n hnD
  refine
    mem_closedCommutator_of_forall_exists_openNormalSubgroupInClass_le_quotient_commutator
      (G := ProfiniteKernelSubgroup psi)
      hC.melnikovFormation.formation hKernel ?_
  intro U
  let Nclosed : ClosedSubgroup sourceData.carrier :=
    ⟨ProfiniteKernelSubgroup psi, isClosed_profiniteKernelSubgroup psi⟩
  rcases exists_openNormalSubgroupInClass_inter_closedSubgroup_le
      (C := C)
      (G := sourceData.carrier) sourceData.isEpimorphicallyFree.hasOpenNormalBasisInClass
      Nclosed U.val.toOpenSubgroup with
    ⟨V₀, hV₀U⟩
  let hfopen : IsOpenMap psi :=
    ProCGroups.ContinuousMonoidHom.isOpenMap_of_surjective_compact_t2 psi hpsi
  let W₀ : OpenNormalSubgroupInClass C H :=
    OpenNormalSubgroupInClass.mapOpenNormal_of_formation
      (C := C) (G := sourceData.carrier)
      hC.melnikovFormation.formation psi hfopen hpsi V₀
  let Q₀ : Type u := sourceData.carrier ⧸ (V₀.val : Subgroup sourceData.carrier)
  let K₀ : Type u := H ⧸ (W₀.val : Subgroup H)
  have hV₀W₀ :
      (V₀.val : Subgroup sourceData.carrier) ≤
        (W₀.val : Subgroup H).comap psi.toMonoidHom := by
    intro g hg
    change psi g ∈ (W₀.val : Subgroup H)
    change psi g ∈
      ((OpenNormalSubgroup.map psi hfopen hpsi V₀.val : OpenNormalSubgroup H) :
        Subgroup H)
    exact (Subgroup.mem_map).2 ⟨g, hg, rfl⟩
  let α₀ : FreeGroup X →* Q₀ :=
    (QuotientGroup.mk' (V₀.val : Subgroup sourceData.carrier)).comp
      (FreeGroup.lift ι)
  let β : Q₀ →* K₀ :=
    QuotientGroup.map
      (N := (V₀.val : Subgroup sourceData.carrier))
      (M := (W₀.val : Subgroup H))
      (f := psi.toMonoidHom) hV₀W₀
  have hCker : C β.ker :=
    hC.hereditary.subgroupClosed β.ker V₀.property
  let : Finite β.ker := C.finite hCker
  rcases ProCGroups.Completion.ProCIntegerIndex.exists_index_kills_finite_group_of_mem
      (C := C)
      hC.melnikovFormation.formation hC.hereditary hCker with
    ⟨j, hpow⟩
  obtain ⟨w, hα₀w, hder⟩ := exists_word_with_zero_stage_derivative hC sourceData
    hbasis psi hpsi htarget n hnD V₀ W₀ hV₀W₀ j
  have hker (m : ProfiniteKernelSubgroup psi) :
      QuotientGroup.mk' (V₀.val : Subgroup sourceData.carrier) m.val ∈ β.ker := by
    change QuotientGroup.mk' (W₀.val : Subgroup H) (psi m.val) = 1
    rw [show psi m.val = 1 from m.property, map_one]
  have hwker : w ∈ (β.comp α₀).ker := by
    change α₀ w ∈ β.ker
    rw [hα₀w]
    exact hker n
  have hcommβ :=
    mem_commutator_ker_of_finiteFoxStageDerivativeVector_eq_zero_finite
      (X := X) α₀ β j.modulus j.positive hpow hwker hder
  let κ : ProfiniteKernelSubgroup psi →* β.ker :=
    ((QuotientGroup.mk' (V₀.val : Subgroup sourceData.carrier)).comp
      (ProfiniteKernelSubgroup psi).subtype).codRestrict β.ker hker
  have hκ_surj : Function.Surjective κ := by
    intro y
    rcases QuotientGroup.mk'_surjective
        (V₀.val : Subgroup sourceData.carrier) y.val with
      ⟨g, hg⟩
    have hβg : β (QuotientGroup.mk' (V₀.val : Subgroup sourceData.carrier) g) = 1 := by
      rw [hg]
      exact y.property
    have hψgW : psi g ∈ (W₀.val : Subgroup H) :=
      (QuotientGroup.eq_one_iff (N := (W₀.val : Subgroup H)) (psi g)).mp hβg
    obtain ⟨v, hvV₀, hvψ⟩ := (Subgroup.mem_map).mp hψgW
    let m : ProfiniteKernelSubgroup psi :=
      ⟨g * v⁻¹, by
        change psi (g * v⁻¹) = 1
        rw [map_mul, map_inv]
        have hvψ' : psi v = psi g := hvψ
        rw [hvψ', mul_inv_cancel]⟩
    refine ⟨m, ?_⟩
    apply Subtype.ext
    change QuotientGroup.mk' (V₀.val : Subgroup sourceData.carrier) (g * v⁻¹) = y.val
    rw [← hg]
    have hvq :
        QuotientGroup.mk' (V₀.val : Subgroup sourceData.carrier) v = 1 :=
      (QuotientGroup.eq_one_iff
        (N := (V₀.val : Subgroup sourceData.carrier)) v).2 hvV₀
    rw [map_mul, map_inv, hvq]
    simp only [QuotientGroup.mk'_apply, inv_one, mul_one]
  have hκkerU :
      κ.ker ≤ (U.val : Subgroup (ProfiniteKernelSubgroup psi)) := by
    intro m hm
    have hq : QuotientGroup.mk' (V₀.val : Subgroup sourceData.carrier) m.val = 1 := by
      exact congrArg Subtype.val hm
    exact hV₀U (x := m) ((QuotientGroup.eq_one_iff
      (N := (V₀.val : Subgroup sourceData.carrier)) m.val).mp hq)
  have hκn_comm : κ n ∈ commutator β.ker := by
    convert hcommβ using 1
    exact Subtype.ext hα₀w.symm
  have hquotU :
      QuotientGroup.mk' (U.val : Subgroup (ProfiniteKernelSubgroup psi)) n ∈
        commutator (ProfiniteKernelSubgroup psi ⧸ (U.val : Subgroup
          (ProfiniteKernelSubgroup psi))) :=
    quotient_mk_mem_commutator_of_surjective_image_mem_commutator
      κ hκ_surj (U.val : Subgroup (ProfiniteKernelSubgroup psi)) hκkerU hκn_comm
  exact ⟨U, le_rfl, hquotU⟩

end

end CrowellExactSequence
