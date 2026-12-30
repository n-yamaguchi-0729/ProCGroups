/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.ProC.MaximalQuotients.NilpotentCharacters.Generation
public import Nyll.ProCGroups.FiniteGroups.NilpotentVariety
public import Nyll.ProCGroups.ProC.MaximalQuotients.ResidualUniversalProperty

/-!
# Counting characters before pronilpotent reduction

Every continuous homomorphism to a finite discrete nilpotent group
descends to the maximal pronilpotent quotient. In particular all prime
character counts on the original group are preserved.
-/

@[expose] public section

namespace ProCGroups.ProC

open FiniteGroupClass FiniteGeneration

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {A : Type*} [Group A] [TopologicalSpace A] [DiscreteTopology A] [Finite A]
  [Group.IsNilpotent A]

/-- Continuous homomorphisms to finite discrete nilpotent groups kill
the pronilpotent residual core, also for targets in other universes. -/
theorem pronilpotentResidualCore_le_ker_of_finite (f : G →ₜ* A) :
    proCResidualCore nilpotent G ≤ f.toMonoidHom.ker := by
  let e := QuotientGroup.quotientKerEquivRange f.toMonoidHom
  have : Finite (G ⧸ f.toMonoidHom.ker) := Finite.of_injective e e.injective
  have : Group.IsNilpotent (G ⧸ f.toMonoidHom.ker) := (Group.isNilpotent_congr e).mpr inferInstance
  have : DiscreteTopology (G ⧸ f.toMonoidHom.ker) :=
    QuotientGroup.discreteTopology (openNormalSubgroup_isOpen (OpenNormalSubgroup.ker f))
  exact proCResidualCore_le_of_proCQuotient _ (ContinuousMonoidHom.isClosed_ker f)
    (HasOpenNormalBasisInClass.of_finite_discrete nilpotent_quotientClosed
      ⟨inferInstance, inferInstance⟩)

/-- Pullback along pronilpotent reduction is a bijection for continuous
homomorphisms into any finite discrete nilpotent group. -/
noncomputable def pronilpotentQuotientHomEquiv :
    ((G ⧸ proCResidualCore nilpotent G) →ₜ* A) ≃ (G →ₜ* A) where
  toFun χ := χ.comp (ContinuousMonoidHom.quotientMk _)
  invFun χ := QuotientGroup.liftₜ _ χ (pronilpotentResidualCore_le_ker_of_finite χ)
  left_inv χ := by
    apply ContinuousMonoidHom.ext
    intro q
    obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective (proCResidualCore nilpotent G) q
    rfl
  right_inv χ := by
    apply ContinuousMonoidHom.ext
    exact fun _ ↦ rfl

attribute [local instance] proCResidualCore_isClosed residualQuotient_totallyDisconnectedSpace

/-- The number of generators needed after maximal pronilpotent
reduction is detected exactly by prime characters on the original
profinite group. -/
theorem topologicallyGeneratedByAtMost_pronilpotentQuotient_iff
    [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G] (d : ℕ) :
    TopologicallyGeneratedByAtMost d (G ⧸ proCResidualCore nilpotent G) ↔
      ∀ p : ℕ, p.Prime → Finite (G →ₜ* Multiplicative (ZMod p)) ∧
        Nat.card (G →ₜ* Multiplicative (ZMod p)) ≤ p ^ d := by
  rw [topologicallyGeneratedByAtMost_iff_pronilpotent_characters
    (proCResidualCoreQuotient_hasOpenNormalBasisInClass nilpotent_formation)]
  refine forall_congr' fun p ↦ forall_congr' fun hp ↦ ?_
  have : Fact p.Prime := ⟨hp⟩
  let e := pronilpotentQuotientHomEquiv (G := G) (A := Multiplicative (ZMod p))
  rw [e.finite_iff, Nat.card_congr e]

end ProCGroups.ProC
