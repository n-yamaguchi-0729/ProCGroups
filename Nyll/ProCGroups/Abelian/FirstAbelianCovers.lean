/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.Abelian.ArithmeticFirstQuotient
public import Nyll.ProCGroups.Abelian.SigmaMixedQuotient
public import Nyll.ProCGroups.Topologies.QuotientMaps
public import Mathlib.Topology.Algebra.OpenSubgroup
public import Nyll.ProCGroups.Topologies.TopologicallyCharacteristicSubgroups

/-!
# First abelian covers inside the Sigma mixed quotient

The arithmetic first quotient kills precisely the closed geometric commutator.
The Sigma mixed quotient maps onto it, with the same original representatives.
For any subgroup of the first quotient, preimage gives an exact correspondence
between open subgroups containing it and open mixed subgroups containing its
full preimage. In particular this applies to the image of a section. The actual
geometric preimage of every such cover contains the original closed commutator.
-/

@[expose] public section

noncomputable section

namespace ProCGroups.Abelian

universe u v

variable {P : Type u} [Group P] [TopologicalSpace P] [IsTopologicalGroup P]

variable (D : Subgroup P) [D.Normal]

namespace MixedAbelianProSigma

variable (sigma : Set ℕ) [CompactSpace D]

omit [D.Normal] [CompactSpace D] in
/-- The actual Sigma mixed kernel lies in the full geometric first-layer kernel. -/
theorem arithmeticKernel_le_first : arithmeticKernel sigma D ≤ arithmeticFirstKernel D := by
  rintro x ⟨d, hd, rfl⟩
  exact ⟨d, kernel_le_closedCommutator sigma hd, rfl⟩

/-- The canonical projection from the Sigma mixed quotient to the full first quotient. -/
def firstProjection : ArithmeticQuotient sigma D →ₜ* ArithmeticFirstQuotient D :=
  QuotientGroup.mapContinuousMonoidHom
    (N := arithmeticKernel sigma D) (M := arithmeticFirstKernel D)
    (ContinuousMonoidHom.id P) (arithmeticKernel_le_first D sigma)

/-- Both first-layer projections use the same arithmetic representative. -/
@[simp] theorem firstProjection_apply_mk (g : P) :
    firstProjection D sigma (arithmeticMk sigma D g) = arithmeticFirstMk D g := rfl

/-- The first-layer projection is onto. -/
theorem firstProjection_surjective : Function.Surjective (firstProjection D sigma) := by
  intro q
  obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective (arithmeticFirstKernel D) q
  exact ⟨arithmeticMk sigma D g, rfl⟩

/-- The first-layer projection is open, as follows from its original quotient projections. -/
theorem firstProjection_isOpenMap : IsOpenMap (firstProjection D sigma) := by
  apply IsOpenMap.of_comp (arithmeticMk sigma D).continuous_toFun
    (QuotientGroup.mk'_surjective (arithmeticKernel sigma D))
  exact QuotientGroup.isOpenMap_coe

/-- Open subgroups above an actual first-layer subgroup correspond exactly under preimage.
Taking the subgroup to be a section image gives the indexing correspondence in criterion (7). -/
def firstOpenSubgroupEquiv (S : Subgroup (ArithmeticFirstQuotient D)) :
    {H : OpenSubgroup (ArithmeticFirstQuotient D) // S ≤ H.toSubgroup} ≃
      {M : OpenSubgroup (ArithmeticQuotient sigma D) //
        S.comap (firstProjection D sigma).toMonoidHom ≤ M.toSubgroup} where
  toFun H :=
    ⟨H.val.comap (firstProjection D sigma).toMonoidHom
      (firstProjection D sigma).continuous_toFun, Subgroup.comap_mono H.property⟩
  invFun M :=
    ⟨⟨M.val.toSubgroup.map (firstProjection D sigma).toMonoidHom,
      firstProjection_isOpenMap D sigma _ M.val.isOpen⟩, by
        intro s hs
        obtain ⟨m, hm⟩ := firstProjection_surjective D sigma s
        refine ⟨m, M.property ?_, hm⟩
        change firstProjection D sigma m ∈ S
        rw [hm]
        exact hs⟩
  left_inv H := by
    apply Subtype.ext
    apply SetLike.coe_injective
    change (((H.val.toSubgroup.comap (firstProjection D sigma).toMonoidHom).map
      (firstProjection D sigma).toMonoidHom : Subgroup (ArithmeticFirstQuotient D)) :
        Set (ArithmeticFirstQuotient D)) = (H.val : Set (ArithmeticFirstQuotient D))
    rw [Subgroup.map_comap_eq_self_of_surjective (firstProjection_surjective D sigma)]
    rfl
  right_inv M := by
    apply Subtype.ext
    apply SetLike.coe_injective
    change (((M.val.toSubgroup.map (firstProjection D sigma).toMonoidHom).comap
      (firstProjection D sigma).toMonoidHom : Subgroup (ArithmeticQuotient sigma D)) :
        Set (ArithmeticQuotient sigma D)) = (M.val : Set (ArithmeticQuotient sigma D))
    rw [Subgroup.comap_map_eq_self
      ((S.ker_le_comap (firstProjection D sigma).toMonoidHom).trans M.property)]
    rfl

/-- The correspondence takes literal preimages on elements. -/
@[simp] theorem mem_firstOpenSubgroupEquiv
    (S : Subgroup (ArithmeticFirstQuotient D))
    (H : {H : OpenSubgroup (ArithmeticFirstQuotient D) // S ≤ H.toSubgroup})
    (g : ArithmeticQuotient sigma D) :
    g ∈ (firstOpenSubgroupEquiv D sigma S H).val ↔ firstProjection D sigma g ∈ H.val := Iff.rfl

/-- Pulling a corresponding mixed cover back to the original arithmetic group gives
the same actual open subgroup as pulling the first-layer cover back directly. -/
theorem firstCoverPreimage_eq (H : OpenSubgroup (ArithmeticFirstQuotient D)) :
    (H.comap (firstProjection D sigma).toMonoidHom
      (firstProjection D sigma).continuous_toFun).comap (arithmeticMk sigma D).toMonoidHom
        (arithmeticMk sigma D).continuous_toFun =
      H.comap (arithmeticFirstMk D).toMonoidHom (arithmeticFirstMk D).continuous_toFun := by
  apply SetLike.coe_injective
  rfl

/-- The mixed-to-first projection commutes with the same marked arithmetic projection. -/
theorem arithmeticFirstProjection_comp_firstProjection
    {Γ : Type v} [Group Γ] [TopologicalSpace Γ]
    (π : P →ₜ* Γ) [CompactSpace π.toMonoidHom.ker] :
    (arithmeticFirstProjection π).comp (firstProjection π.toMonoidHom.ker sigma) =
      arithmeticProjection sigma π := by
  apply ContinuousMonoidHom.ext
  intro q
  obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective (arithmeticKernel sigma π.toMonoidHom.ker) q
  rfl

end MixedAbelianProSigma

end ProCGroups.Abelian
