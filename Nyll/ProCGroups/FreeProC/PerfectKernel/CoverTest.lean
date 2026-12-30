/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.Topology.Algebra.Category.ProfiniteGrp.Basic
public import Nyll.ProCGroups.FreeProC.PerfectKernel.PerfectResidual

/-!
# Testing abelian extension closure on covers of finite groups
-/

@[expose] public section

namespace ProCGroups.ProC

open FiniteGroupClass

universe u

variable {C : FiniteGroupClass.{u}} (hC : C.Variety)
    {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G]

include hC

/-- A finite quotient with a perfect-residual cover belongs to the
variety whenever its quotient by an abelian kernel does. -/
theorem mem_of_abelian_kernel_of_perfect_cover
    {Q : Type u} [Group Q] [Finite Q] [TopologicalSpace Q] [DiscreteTopology Q]
    (N : Subgroup Q) [N.Normal] (ha : abelian N) (hQ : C (Q ⧸ N))
    (f : G →ₜ* Q) (hf : Function.Surjective f)
    (hp : Subgroup.closedCommutator (proCResidualCore C G) = ⊤) : C Q := by
  have hF := (variety_formation hC C.isomClosed)
  have hm := map_proCResidualCore_eq_of_epimorphism hF f hf
  have hk : proCResidualCore C Q ≤ N :=
    (proCResidualCore_le_iff_proCQuotient hF N (isClosed_discrete _)).mpr
      ((hasOpenNormalBasisInClass_iff_mem_of_discrete hF).mpr hQ)
  apply (proCResidualCore_eq_bot_iff_mem hF).mp
  rw [← hm]
  apply map_eq_bot_of_perfect_of_abelian _ hp f
  rw [hm]
  exact (Hereditary.of_subgroupClosed_isomClosed abelian_variety.subgroupClosed
    abelian.isomClosed).of_injective ha _ (Subgroup.inclusion_injective hk)

/-- Perfectness of the residual core can be tested on any chosen
family of covers of the finite groups in the extension-closed envelope. -/
theorem abelianKernelExtensionClosed_iff_exists_cover :
    C.AbelianKernelExtensionClosed ↔
    ∀ (Q : Type u) [Group Q] [Finite Q] [TopologicalSpace Q] [DiscreteTopology Q],
      compositionClass C Q → ∃ F : ProfiniteGrp.{u}, ∃ f : F →ₜ* Q,
        Function.Surjective f ∧ Subgroup.closedCommutator (proCResidualCore C F) = ⊤ := by
  constructor
  · intro hA Q _ _ _ _ hQ
    exact ⟨ProfiniteGrp.of Q, ContinuousMonoidHom.id Q, Function.surjective_id,
      closedCommutator_proCResidualCore_eq_top hC hA
        (HasOpenNormalBasisInClass.of_finite_discrete
          hC.compositionClass_fullFormation.melnikovFormation.formation.quotientClosed hQ)⟩
  · intro h Q _ N _ ha hn hq
    have hQ := hC.compositionClass_fullFormation.melnikovFormation.extensionClosed N
      (hC.mem_compositionClass hn) (hC.mem_compositionClass hq)
    have : Finite Q := finite hQ
    let : TopologicalSpace Q := ⊥
    have : DiscreteTopology Q := ⟨rfl⟩
    obtain ⟨F, f, hf, hp⟩ := h Q hQ
    exact mem_of_abelian_kernel_of_perfect_cover hC N ha hq f hf hp

/-- Equivalently, the residual core is topologically perfect in every
pro-group in the extension-closed envelope. -/
theorem abelianKernelExtensionClosed_iff_perfect_residual :
    C.AbelianKernelExtensionClosed ↔
      ∀ F : ProfiniteGrp.{u}, HasOpenNormalBasisInClass (compositionClass C) F →
        Subgroup.closedCommutator (proCResidualCore C F) = ⊤ := by
  refine ⟨fun hA _ ↦ closedCommutator_proCResidualCore_eq_top hC hA, ?_⟩
  intro h
  apply (abelianKernelExtensionClosed_iff_exists_cover hC).mpr
  intro Q _ _ _ _ hQ
  exact ⟨ProfiniteGrp.of Q, ContinuousMonoidHom.id Q, Function.surjective_id,
    h (ProfiniteGrp.of Q) (HasOpenNormalBasisInClass.of_finite_discrete
      hC.compositionClass_fullFormation.melnikovFormation.formation.quotientClosed hQ)⟩

end ProCGroups.ProC
