/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.Abelian.FiniteQuotientDescent
public import Nyll.ProCGroups.ProC.MaximalQuotients.ResidualFiniteDescent
public import Nyll.ProCGroups.ProC.MaximalQuotients.ResidualQuotient
public import Nyll.ProCGroups.ProC.MaximalQuotients.UniversalProperty
public import Nyll.ProCGroups.ProC.OpenNormalSubgroups.ProCGroup
public import Nyll.ProCGroups.Profinite.OpenSubgroups
public import Nyll.ProCGroups.Topologies.ContinuousMonoidHom

/-!
# Recovering a residual-quotient kernel from abelian finite quotients

For a hereditary formation whose finite groups have abelian Sigma commutator, the kernel of
the actual induced residual-quotient map is the intersection of the finite quotient kernels
selected by the abelianized kernel of the original map.

Only formation and hereditary closure are required. In particular, this does not require the
extension closure of a full formation, which is unavailable for the abelian-by-abelian
formation.

The finite quotients in the intersection are the canonical quotients by open normal
subgroups. Thus the indexing family contains exactly the kernels of the corresponding
arbitrary surjective continuous finite quotient maps. The admissibility condition is imposed
after composition with the projection from the original group, so no identification of
abelianizations is implicit.

The input is a continuous group epimorphism with pro-p abelianized kernels over open
subgroups defining finite abelian quotients. No geometric specialization map or lifting of
covers is asserted here.
-/

@[expose] public section

noncomputable section

namespace ProCGroups.ProC

open Abelian

universe u

variable {C : FiniteGroupClass.{u}}
variable {G Q : Type u}
  [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G]
  [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q]
  [CompactSpace Q] [T2Space Q] [TotallyDisconnectedSpace Q]

/-- The actual residual-quotient kernel is the intersection of all finite
quotient kernels whose abelianization kills the original abelianized
kernel. The formation hypotheses concern only the finite target groups;
the descent and finite-quotient separation are proved here. Only open
subgroups with finite abelian quotient are used. -/
theorem ker_residualQuotientMap_eq_iInf_abelian_finite_quotients
    (hForm : FiniteGroupClass.Formation C)
    (hHer : FiniteGroupClass.Hereditary C)
    (p : ℕ) [Fact p.Prime] {sigma : Set ℕ} (hp : p ∉ sigma)
    (hClass : ∀ (A : Type u) [Group A], C A →
      IsMulCommutative (commutator A) ∧
        FiniteGroupClass.sigmaGroup sigma (commutator A))
    (f : G →ₜ* Q) (hf : Function.Surjective f)
    (hopen : ∀ H : OpenSubgroup Q,
      Subgroup.closedCommutator Q ≤ (H : Subgroup Q) →
      HasOpenNormalBasisInClass (FiniteGroupClass.pGroup p)
        (TopologicalAbelianization.map
          (ContinuousMonoidHom.restrictPreimage f (H : Subgroup Q))).toMonoidHom.ker) :
    (residualQuotientMap hHer f).toMonoidHom.ker =
      ⨅ (U : OpenNormalSubgroup (G ⧸ proCResidualCore C G))
        (_ : (TopologicalAbelianization.map f).toMonoidHom.ker ≤
          (TopologicalAbelianization.map
            ((OpenNormalSubgroup.quotientProj U).comp
              (ContinuousMonoidHom.quotientMk (proCResidualCore C G)))).toMonoidHom.ker),
        (U : Subgroup (G ⧸ proCResidualCore C G)) := by
  have : IsClosed (proCResidualCore C G : Set G) := proCResidualCore_isClosed C G
  have : IsClosed (proCResidualCore C Q : Set Q) := proCResidualCore_isClosed C Q
  have hG : HasOpenNormalBasisInClass C (G ⧸ proCResidualCore C G) :=
    proCResidualCoreQuotient_hasOpenNormalBasisInClass hForm
  have hQ : HasOpenNormalBasisInClass C (Q ⧸ proCResidualCore C Q) :=
    proCResidualCoreQuotient_hasOpenNormalBasisInClass hForm
  apply le_antisymm
  · refine le_iInf fun U => le_iInf fun hU => ?_
    let A := (G ⧸ proCResidualCore C G) ⧸
      (U : Subgroup (G ⧸ proCResidualCore C G))
    have hA : C A := hG.quotient_mem hForm U
    have : Finite A := C.finite hA
    have : DiscreteTopology A :=
      QuotientGroup.discreteTopology (openNormalSubgroup_isOpen U)
    have : IsMulCommutative (commutator A) := (hClass A hA).1
    let q : G →ₜ* A :=
      (OpenNormalSubgroup.quotientProj U).comp
        (ContinuousMonoidHom.quotientMk (proCResidualCore C G))
    obtain ⟨r, hr, -⟩ :=
      (existsUnique_factor_iff_abelian_kernel_of_proP_open_kernels
        p hp f hf hopen (hClass A hA).2 q).mpr hU
    have hAbasis : HasOpenNormalBasisInClass C A :=
      HasOpenNormalBasisInClass.of_finite_discrete hForm.quotientClosed hA
    have hrkill : proCResidualCore C Q ≤ r.toMonoidHom.ker :=
      proCResidualCore_le_ker_of_continuousMonoidHom_to_proC hHer r hAbasis
    intro x hx
    obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective (proCResidualCore C G) x
    have hfg : f g ∈ proCResidualCore C Q := by
      apply (QuotientGroup.eq_one_iff (N := proCResidualCore C Q) (f g)).mp
      exact (residualQuotientMap_apply_mk hHer f g).symm.trans hx
    have hpoint : r (f g) = q g := DFunLike.congr_fun hr g
    exact OpenNormalSubgroup.quotientProj_eq_one_iff.mp
      (hpoint.symm.trans (hrkill hfg))
  · intro x hx
    change residualQuotientMap hHer f x = 1
    apply hQ.eq_one_of_mem_all_openNormalSubgroupInClass
    intro V
    let U : OpenNormalSubgroup (G ⧸ proCResidualCore C G) :=
      OpenNormalSubgroup.comap (residualQuotientMap hHer f).toMonoidHom
        (residualQuotientMap hHer f).continuous_toFun V.val
    let q : G →ₜ* (G ⧸ proCResidualCore C G) ⧸
        (U : Subgroup (G ⧸ proCResidualCore C G)) :=
      (OpenNormalSubgroup.quotientProj U).comp
        (ContinuousMonoidHom.quotientMk (proCResidualCore C G))
    have hker : f.toMonoidHom.ker ≤ q.toMonoidHom.ker := by
      intro g hg
      apply OpenNormalSubgroup.quotientProj_eq_one_iff.mpr
      change residualQuotientMap hHer f
        (QuotientGroup.mk' (proCResidualCore C G) g) ∈
          (V.val : Subgroup (Q ⧸ proCResidualCore C Q))
      rw [residualQuotientMap_apply_mk, show f g = 1 from hg, map_one]
      exact V.val.one_mem'
    have hab : (TopologicalAbelianization.map f).toMonoidHom.ker ≤
        (TopologicalAbelianization.map q).toMonoidHom.ker := by
      rw [TopologicalAbelianization.ker_map_of_surjective f hf]
      rintro a ⟨g, hg, rfl⟩
      change TopologicalAbelianization.mk _ (q g) = 1
      rw [show q g = 1 from hker hg, map_one]
    have hxU : x ∈ (U : Subgroup (G ⧸ proCResidualCore C G)) :=
      (Subgroup.mem_iInf.mp ((Subgroup.mem_iInf.mp hx) U)) hab
    exact hxU

end ProCGroups.ProC
