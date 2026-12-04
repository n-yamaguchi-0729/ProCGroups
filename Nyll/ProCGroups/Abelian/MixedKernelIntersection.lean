/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.ProC.MaximalQuotients.ResidualAbelianKernelIntersection
public import Nyll.ProCGroups.Abelian.SigmaExactSequence

/-!
# The kernel formula on the actual mixed quotient

This file applies the finite-quotient intersection theorem to the actual Sigma mixed
quotient. The original full abelianization is retained in the admissibility condition. The
mixed kernel comparison is the proved `residualCore_eq_kernel`, not an additional
hypothesis. The induced map commutes with the original `toAbelianization`; the
representative formula retains the full abelianization of the same `f`.

The result is purely group-theoretic. Geometric specialization and the cover-lifting
argument which produces its abelian-cover hypotheses remain separate inputs to the later
geometric theorem.
-/

@[expose] public section

noncomputable section

namespace ProCGroups.Abelian.MixedAbelianProSigma

open ProC

universe u

variable (sigma : Set ℕ)
variable {G Q : Type u}
  [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] [CompactSpace Q]

/-- The original map induces a continuous map on the actual mixed quotients. -/
def quotientMap (f : G →ₜ* Q) :
    Quotient (G := G) sigma →ₜ* Quotient (G := Q) sigma :=
  QuotientGroup.mapContinuousMonoidHom (N := kernel sigma G) (M := kernel sigma Q) f
    (fun x hx => map_kernel_le sigma f ⟨x, hx, rfl⟩)

/-- The induced map retains the original group representative. -/
@[simp] theorem quotientMap_apply_mk (f : G →ₜ* Q) (g : G) :
    quotientMap sigma f (QuotientGroup.mk' (kernel sigma G) g) =
      QuotientGroup.mk' (kernel sigma Q) (f g) := rfl

/-- A continuous epimorphism induces an epimorphism of the actual mixed quotients. -/
theorem quotientMap_surjective (f : G →ₜ* Q) (hf : Function.Surjective f) :
    Function.Surjective (quotientMap sigma f) := by
  intro x
  obtain ⟨q, rfl⟩ := QuotientGroup.mk'_surjective (kernel sigma Q) x
  obtain ⟨g, rfl⟩ := hf q
  exact ⟨QuotientGroup.mk' (kernel sigma G) g, rfl⟩

/-- The actual mixed projections retain the original continuous map. -/
theorem quotientMap_comp_mk (f : G →ₜ* Q) :
    (quotientMap sigma f).comp (mk (G := G) sigma) =
      (mk (G := Q) sigma).comp f := by
  apply _root_.ContinuousMonoidHom.ext
  intro g
  rfl

/-- After the existing full-abelian projection, a mixed representative
is sent to the full abelian class of the original image under `f`. -/
@[simp] theorem toAbelianization_quotientMap_apply_mk (f : G →ₜ* Q) (g : G) :
    toAbelianization (G := Q) sigma
        (quotientMap sigma f (mk (G := G) sigma g)) =
      TopologicalAbelianization.mk Q (f g) := rfl

/-- The induced mixed map preserves the original full-abelian projection. No prime-restricted
abelianization or separately chosen abelian comparison is substituted for this square. -/
theorem toAbelianization_comp_quotientMap (f : G →ₜ* Q) :
    (toAbelianization (G := Q) sigma).comp (quotientMap sigma f) =
      (TopologicalAbelianization.map f).comp (toAbelianization (G := G) sigma) := by
  apply _root_.ContinuousMonoidHom.ext
  intro x
  obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective (kernel sigma G) x
  rfl

variable [T2Space G] [T2Space Q] [TotallyDisconnectedSpace G] [TotallyDisconnectedSpace Q]

/-- The mixed specialization kernel is the intersection of the admissible
finite quotient kernels. The pro-p condition is needed only over open
subgroups defining finite abelian quotients. It is not asserted from
geometric data here. -/
theorem ker_quotientMap_eq_iInf_abelian_finite_quotients
    (p : ℕ) [Fact p.Prime] (hp : p ∉ sigma)
    (f : G →ₜ* Q) (hf : Function.Surjective f)
    (hopen : ∀ H : OpenSubgroup Q,
      Subgroup.closedCommutator Q ≤ (H : Subgroup Q) →
      HasOpenNormalBasisInClass (FiniteGroupClass.pGroup p)
        (TopologicalAbelianization.map
          (ContinuousMonoidHom.restrictPreimage f (H : Subgroup Q))).toMonoidHom.ker) :
    (quotientMap sigma f).toMonoidHom.ker =
      ⨅ (U : OpenNormalSubgroup (Quotient (G := G) sigma))
        (_ : (TopologicalAbelianization.map f).toMonoidHom.ker ≤
          (TopologicalAbelianization.map
            ((OpenNormalSubgroup.quotientProj U).comp (mk sigma))).toMonoidHom.ker),
        (U : Subgroup (Quotient (G := G) sigma)) := by
  have hHer : FiniteGroupClass.Hereditary
      (FiniteGroupClass.abelianSigmaByAbelian sigma) :=
    FiniteGroupClass.Hereditary.of_subgroupClosed_isomClosed
      (FiniteGroupClass.abelianSigmaByAbelian_subgroupClosed sigma)
      (FiniteGroupClass.isomClosed _)
  have hClass (A : Type u) [Group A]
      (hA : FiniteGroupClass.abelianSigmaByAbelian sigma A) :
      IsMulCommutative (commutator A) ∧
        FiniteGroupClass.sigmaGroup sigma (commutator A) := by
    have : Finite A := hA.1
    exact ⟨IsMulCommutative.of_comm hA.2.1, ⟨inferInstance, hA.2.2⟩⟩
  have h := ProC.ker_residualQuotientMap_eq_iInf_abelian_finite_quotients
    (FiniteGroupClass.abelianSigmaByAbelian_formation sigma) hHer
    p hp hClass f hf hopen
  let kernelStatement (N : Subgroup G) (M : Subgroup Q) : Prop :=
    ∀ [N.Normal] [M.Normal] (hNM : N ≤ M.comap f.toMonoidHom),
      (QuotientGroup.mapContinuousMonoidHom (N := N) (M := M) f hNM).toMonoidHom.ker =
        ⨅ (U : OpenNormalSubgroup (G ⧸ N))
          (_ : (TopologicalAbelianization.map f).toMonoidHom.ker ≤
            (TopologicalAbelianization.map
              ((OpenNormalSubgroup.quotientProj U).comp
                (ContinuousMonoidHom.quotientMk N))).toMonoidHom.ker),
          (U : Subgroup (G ⧸ N))
  have hResidual : kernelStatement
      (proCResidualCore (FiniteGroupClass.abelianSigmaByAbelian sigma) G)
      (proCResidualCore (FiniteGroupClass.abelianSigmaByAbelian sigma) Q) := by
    intro _ _ _
    exact h
  have hMixed : kernelStatement (kernel sigma G) (kernel sigma Q) :=
    @Eq.mp
      (kernelStatement
        (proCResidualCore (FiniteGroupClass.abelianSigmaByAbelian sigma) G)
        (proCResidualCore (FiniteGroupClass.abelianSigmaByAbelian sigma) Q))
      (kernelStatement (kernel sigma G) (kernel sigma Q))
      (congrArg₂ kernelStatement
      (residualCore_eq_kernel (G := G) sigma)
      (residualCore_eq_kernel (G := Q) sigma)) @hResidual
  exact hMixed (fun x hx => map_kernel_le sigma f ⟨x, hx, rfl⟩)

end ProCGroups.Abelian.MixedAbelianProSigma
