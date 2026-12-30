/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.FiniteGroups.AbelianSigmaByAbelian
public import Nyll.ProCGroups.Abelian.SigmaCoverImage
public import Nyll.ProCGroups.Abelian.SigmaMixedFiniteDescent

/-!
# Identification of the formation quotient with the explicit mixed quotient

The finite quotient criterion identifies the actual residual kernel of the formation with
the kernel defined through the abelianization of the closed commutator. No extension-closure
of this formation is required.
-/

@[expose] public section

noncomputable section

namespace ProCGroups.Abelian.MixedAbelianProSigma

open ProC
open scoped IsMulCommutative

universe u

variable (sigma : Set ℕ)
variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G]

/-- The original finite formation is exactly the finite quotient class of the mixed group. -/
theorem kernel_le_ker_iff_formation
    {Q : Type u} [Group Q] [TopologicalSpace Q] [DiscreteTopology Q] [Finite Q]
    (q : G →ₜ* Q) (hq : Function.Surjective q) :
    kernel sigma G ≤ q.toMonoidHom.ker ↔
      FiniteGroupClass.abelianSigmaByAbelian sigma Q := by
  rw [kernel_le_ker_finite_iff sigma q hq,
    Subgroup.closedCommutator_eq_commutator_of_discrete]
  constructor
  · rintro ⟨hcomm, hSigma⟩
    let : IsMulCommutative (commutator Q) := hcomm
    exact ⟨inferInstance, fun a b => mul_comm a b, hSigma.2⟩
  · intro hQ
    exact ⟨IsMulCommutative.of_comm hQ.2.1, inferInstance, hQ.2.2⟩

/-- The explicit mixed quotient is pro-formation, as detected by all its finite quotients. -/
theorem quotient_hasOpenNormalBasisInClass :
    HasOpenNormalBasisInClass (FiniteGroupClass.abelianSigmaByAbelian sigma)
      (Quotient (G := G) sigma) := by
  let : TotallyDisconnectedSpace (Quotient (G := G) sigma) :=
    totallyDisconnectedSpace_quotient_closedNormal (kernel sigma G) (kernel_isClosed sigma)
  apply HasOpenNormalBasisInClass.of_allOpenNormalQuotients
  intro U
  let q : G →ₜ* Quotient (G := G) sigma :=
    ⟨QuotientGroup.mk' (kernel sigma G), QuotientGroup.continuous_mk⟩
  let f := (OpenNormalSubgroup.quotientProj U).comp q
  have hf : Function.Surjective f :=
    (OpenNormalSubgroup.quotientProj_surjective U).comp
      (QuotientGroup.mk'_surjective (kernel sigma G))
  apply (kernel_le_ker_iff_formation sigma f hf).mp
  intro g hg
  change OpenNormalSubgroup.quotientProj U (q g) = 1
  have hq : q g = 1 := (QuotientGroup.eq_one_iff g).mpr hg
  rw [hq, map_one]

/-- The formation residual kernel equals the explicit kernel on the closed commutator. -/
theorem residualCore_eq_kernel :
    proCResidualCore (FiniteGroupClass.abelianSigmaByAbelian sigma) G =
      kernel sigma G := by
  apply le_antisymm
  · exact proCResidualCore_le_of_proCQuotient (kernel sigma G) (kernel_isClosed sigma)
      (quotient_hasOpenNormalBasisInClass sigma)
  · intro g hg
    let R := proCResidualCore (FiniteGroupClass.abelianSigmaByAbelian sigma) G
    let : IsClosed (R : Set G) := proCResidualCore_isClosed _ _
    have hR := proCResidualCoreQuotient_hasOpenNormalBasisInClass (G := G)
      (FiniteGroupClass.abelianSigmaByAbelian_formation sigma)
    apply (QuotientGroup.eq_one_iff (N := R) g).mp
    apply hR.eq_one_of_mem_all_openNormalSubgroupInClass
    intro U
    let q : G →ₜ* G ⧸ R := ⟨QuotientGroup.mk' R, QuotientGroup.continuous_mk⟩
    let f := (OpenNormalSubgroupInClass.quotientProj U).comp q
    have hf : Function.Surjective f :=
      (OpenNormalSubgroupInClass.quotientProj_surjective U).comp
        (QuotientGroup.mk'_surjective R)
    have : Finite ((G ⧸ R) ⧸ (U.val : Subgroup (G ⧸ R))) :=
      (FiniteGroupClass.abelianSigmaByAbelian sigma).finite U.property
    have hkill := (kernel_le_ker_iff_formation sigma f hf).mpr U.property
    exact OpenNormalSubgroupInClass.quotientProj_eq_one_iff.mp (hkill hg)

end ProCGroups.Abelian.MixedAbelianProSigma
