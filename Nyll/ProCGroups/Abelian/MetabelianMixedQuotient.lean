/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729).
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.Abelian.SigmaMixedQuotient
public import Nyll.ProCGroups.Abelian.TopologicalAbelianizationKernel
public import Nyll.ProCGroups.Topologies.ContinuousMulEquiv
public import Nyll.ProCGroups.Topologies.QuotientMaps
public import Nyll.ProCGroups.Topologies.TopologicallyCharacteristicSubgroups

/-!
# The mixed quotient is determined by the metabelian quotient

The second closed derived subgroup is contained in the Sigma mixed kernel.
More precisely, a continuous surjection whose kernel is contained in the
second closed derived subgroup induces an isomorphism on mixed quotients.
The proof identifies the abelianizations of the original closed commutators
and transports their actual pro-Sigma residual kernels in both directions.
No comparison of those kernels is taken as an additional hypothesis.
-/

@[expose] public section

noncomputable section

namespace ProCGroups.Abelian.MixedAbelianProSigma

open ProC FiniteStepSolvableQuotients

universe u

variable (sigma : Set ℕ)
variable {G H : Type u}
  [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [Group H] [TopologicalSpace H] [IsTopologicalGroup H]

private theorem secondDerived_eq_map_closedCommutator :
    topDerivedTop G 2 =
      (Subgroup.closedCommutator (Subgroup.closedCommutator G)).map
        (Subgroup.closedCommutator G).subtype := by
  have h := topDerived_one_map_subtype_eq_of_isClosed_subgroup
    (H := Subgroup.closedCommutator G) (K := ⊤)
    (Subgroup.isClosed_closedCommutator G)
  rw [Subgroup.map_top, Subgroup.range_subtype] at h
  exact h.symm

/-- The mixed quotient kills the second closed derived subgroup, for every Sigma. -/
theorem secondDerived_le_kernel : topDerivedTop G 2 ≤ kernel sigma G := by
  rw [secondDerived_eq_map_closedCommutator]
  rintro x ⟨d, hd, rfl⟩
  refine ⟨d, ?_, rfl⟩
  change TopologicalAbelianization.mk (Subgroup.closedCommutator G) d ∈
    proCResidualCore (FiniteGroupClass.sigmaGroup sigma)
      (TopologicalAbelianization (Subgroup.closedCommutator G))
  rw [TopologicalAbelianization.mk_eq_one_iff.mpr hd]
  exact Subgroup.one_mem _

variable [CompactSpace G] [CompactSpace H] [T2Space H]

omit [CompactSpace H] in
/-- Continuous epimorphisms from compact groups surject on the closed commutators. -/
theorem derivedMap_surjective (f : G →ₜ* H) (hf : Function.Surjective f) :
    Function.Surjective (MixedAbelianProP.derivedMap f) := by
  have htop : (⊤ : Subgroup G).map f.toMonoidHom = ⊤ := by
    rw [Subgroup.map_top, MonoidHom.range_eq_top]
    exact hf
  have hcomm : (Subgroup.closedCommutator G).map f.toMonoidHom =
      Subgroup.closedCommutator H :=
    map_closedCommutator_eq_of_map_eq (f := f) htop htop
      (f.continuous.isClosedMap _ (Subgroup.isClosed_closedCommutator G))
  intro y
  obtain ⟨x, hx, hxy⟩ := hcomm.ge y.property
  exact ⟨⟨x, hx⟩, Subtype.ext hxy⟩

/-- Killing a subgroup of the second closed derived subgroup leaves exactly
 the same Sigma mixed kernel after pullback. -/
theorem kernel_eq_comap_of_ker_le_secondDerived
    (f : G →ₜ* H) (hf : Function.Surjective f)
    (hker : f.toMonoidHom.ker ≤ topDerivedTop G 2) :
    kernel sigma G = (kernel sigma H).comap f.toMonoidHom := by
  let C := Subgroup.closedCommutator G
  let D := Subgroup.closedCommutator H
  have : CompactSpace C :=
    (Subgroup.isClosed_closedCommutator G).isClosedEmbedding_subtypeVal.compactSpace
  have : CompactSpace D :=
    (Subgroup.isClosed_closedCommutator H).isClosedEmbedding_subtypeVal.compactSpace
  let d : C →ₜ* D := MixedAbelianProP.derivedMap f
  have hd : Function.Surjective d := derivedMap_surjective f hf
  have hdker : d.toMonoidHom.ker ≤ Subgroup.closedCommutator C := by
    intro x hx
    have hfx : f x.val = 1 := congrArg Subtype.val (show d x = 1 from hx)
    have hx₂ := hker hfx
    rw [secondDerived_eq_map_closedCommutator] at hx₂
    obtain ⟨z, hz, hzx⟩ := hx₂
    exact (Subtype.ext hzx : z = x) ▸ hz
  let a := TopologicalAbelianization.map d
  have ha_injective : Function.Injective a :=
    (TopologicalAbelianization.injective_map_iff_ker_le_closedCommutator d hd).mpr hdker
  have ha_surjective : Function.Surjective a := by
    intro z
    obtain ⟨y, rfl⟩ := TopologicalAbelianization.surjective_mk D z
    obtain ⟨x, rfl⟩ := hd y
    exact ⟨TopologicalAbelianization.mk C x, rfl⟩
  let e : TopologicalAbelianization C ≃ₜ* TopologicalAbelianization D :=
    ContinuousMulEquiv.ofBijectiveCompactToT2 a.toMonoidHom a.continuous
      ⟨ha_injective, ha_surjective⟩
  let R₁ := proCResidualCore (FiniteGroupClass.sigmaGroup sigma)
    (TopologicalAbelianization C)
  let R₂ := proCResidualCore (FiniteGroupClass.sigmaGroup sigma)
    (TopologicalAbelianization D)
  have hresidual (z : TopologicalAbelianization C) (hz : e z ∈ R₂) : z ∈ R₁ := by
    have hback := map_proCResidualCore_le_of_continuousMonoidHom
      (FiniteGroupClass.sigmaGroup_fullFormation sigma).hereditary
      (ContinuousMonoidHom.toContinuousMonoidHom e.symm)
      ⟨e z, hz, rfl⟩
    exact (e.symm_apply_apply z) ▸ hback
  apply le_antisymm
  · intro x hx
    exact map_kernel_le sigma f ⟨x, hx, rfl⟩
  · intro x hx
    obtain ⟨y, hy, hyx⟩ := hx
    obtain ⟨g, hgy⟩ := hd y
    have hfgx : f g.val = f x := (congrArg Subtype.val hgy).trans hyx
    have hdiff : x * g.val⁻¹ ∈ f.toMonoidHom.ker := by
      change f (x * g.val⁻¹) = 1
      rw [map_mul, map_inv, hfgx, mul_inv_cancel]
    have hdiffC : x * g.val⁻¹ ∈ C :=
      (show topDerivedTop G 2 ≤ C from topDerivedTop_antitone (by decide : 1 ≤ 2))
        (hker hdiff)
    have hxC : x ∈ C := by
      have h := C.mul_mem hdiffC g.property
      simpa only [mul_assoc, inv_mul_cancel, mul_one] using h
    let xC : C := ⟨x, hxC⟩
    have hdxC : d xC = y := Subtype.ext hyx.symm
    have hxR : e (TopologicalAbelianization.mk C xC) ∈ R₂ := by
      change TopologicalAbelianization.mk D (d xC) ∈ R₂
      rw [hdxC]
      exact hy
    exact ⟨xC, hresidual _ hxR, rfl⟩

/-- The actual mixed quotient is unchanged by such a continuous surjection. -/
def quotientEquivOfKerLeSecondDerived
    (f : G →ₜ* H) (hf : Function.Surjective f)
    (hker : f.toMonoidHom.ker ≤ topDerivedTop G 2) :
    Quotient sigma (G := G) ≃ₜ* Quotient sigma (G := H) := by
  have : IsClosed (kernel sigma H : Set H) := kernel_isClosed sigma
  let q : Quotient sigma (G := G) →ₜ* Quotient sigma (G := H) :=
    QuotientGroup.mapContinuousMonoidHom (N := kernel sigma G) (M := kernel sigma H) f
      (fun x hx => map_kernel_le sigma f ⟨x, hx, rfl⟩)
  have hq_injective : Function.Injective q := by
    apply (MonoidHom.ker_eq_bot_iff q.toMonoidHom).mp
    apply (Subgroup.eq_bot_iff_forall _).mpr
    intro z hz
    obtain ⟨x, rfl⟩ := QuotientGroup.mk'_surjective (kernel sigma G) z
    apply (QuotientGroup.eq_one_iff (N := kernel sigma G) x).mpr
    apply (kernel_eq_comap_of_ker_le_secondDerived sigma f hf hker).ge
    exact (QuotientGroup.eq_one_iff (N := kernel sigma H) (f x)).mp hz
  have hq_surjective : Function.Surjective q := by
    intro z
    obtain ⟨y, rfl⟩ := QuotientGroup.mk'_surjective (kernel sigma H) z
    obtain ⟨x, rfl⟩ := hf y
    exact ⟨QuotientGroup.mk' (kernel sigma G) x, rfl⟩
  exact ContinuousMulEquiv.ofBijectiveCompactToT2 q.toMonoidHom q.continuous
    ⟨hq_injective, hq_surjective⟩

/-- The comparison is induced by the original map, not an independently chosen isomorphism. -/
@[simp] theorem quotientEquivOfKerLeSecondDerived_apply_mk
    (f : G →ₜ* H) (hf : Function.Surjective f)
    (hker : f.toMonoidHom.ker ≤ topDerivedTop G 2) (x : G) :
    quotientEquivOfKerLeSecondDerived sigma f hf hker
        (QuotientGroup.mk' (kernel sigma G) x) =
      QuotientGroup.mk' (kernel sigma H) (f x) := rfl

/-- In particular, the original metabelian quotient determines the mixed quotient. -/
def metabelianMixedEquiv :
    Quotient sigma (G := G) ≃ₜ* Quotient sigma (G := MaxSolvQuot G 2) :=
  quotientEquivOfKerLeSecondDerived sigma (continuousToMaxSolvQuot G 2)
    (QuotientGroup.mk'_surjective (topDerivedTop G 2))
    (fun x hx => (QuotientGroup.eq_one_iff (N := topDerivedTop G 2) x).mp hx)

/-- The metabelian comparison retains the same original representative. -/
@[simp] theorem metabelianMixedEquiv_apply_mk (x : G) :
    metabelianMixedEquiv sigma (QuotientGroup.mk' (kernel sigma G) x) =
      QuotientGroup.mk' (kernel sigma (MaxSolvQuot G 2)) (toMaxSolvQuot G 2 x) := rfl

end ProCGroups.Abelian.MixedAbelianProSigma
