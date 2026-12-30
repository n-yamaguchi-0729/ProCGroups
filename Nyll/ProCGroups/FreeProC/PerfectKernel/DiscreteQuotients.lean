/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.FreeProC.ResidualQuotients.FiniteKernels

/-!
# Recognizing a formation by vanishing of its residual core
-/

@[expose] public section

namespace ProCGroups.ProC

open FiniteGroupClass

universe u

variable {C : FiniteGroupClass.{u}} (hC : C.Formation)
    {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G]

attribute [local instance] proCResidualCore_isClosed residualQuotient_totallyDisconnectedSpace

include hC

omit [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G] [IsTopologicalGroup G] in
/-- Every discrete continuous quotient of a pro-`C` group belongs to `C`. -/
theorem HasOpenNormalBasisInClass.mem_of_discrete_epimorphism
    (hG : HasOpenNormalBasisInClass C G) {Q : Type u} [Group Q] [TopologicalSpace Q]
    [DiscreteTopology Q] (f : G →ₜ* Q) (hf : Function.Surjective f) : C Q :=
  C.mem_of_mulEquiv (QuotientGroup.quotientKerEquivOfSurjective f.toMonoidHom hf)
    (HasOpenNormalBasisInClass.quotient_mem hC hG (OpenNormalSubgroup.ker f))

omit [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G] [IsTopologicalGroup G] in
/-- For discrete groups having a pro-`C` basis is precisely membership in `C`. -/
theorem hasOpenNormalBasisInClass_iff_mem_of_discrete [DiscreteTopology G] :
    HasOpenNormalBasisInClass C G ↔ C G := by
  refine ⟨fun h ↦ h.mem_of_discrete_epimorphism hC (ContinuousMonoidHom.id G)
    Function.surjective_id, ?_⟩
  intro hG
  have := C.finite hG
  exact HasOpenNormalBasisInClass.of_finite_discrete hC.quotientClosed hG

/-- A profinite group is pro-`C` iff its residual core is trivial. -/
theorem proCResidualCore_eq_bot_iff :
    proCResidualCore C G = ⊥ ↔ HasOpenNormalBasisInClass C G := by
  constructor
  · intro he
    have hq := proCResidualCoreQuotient_hasOpenNormalBasisInClass (G := G) hC
    exact hq.ofContinuousMulEquiv
      (ContinuousMonoidHom.quotientContinuousMulEquivOfSurjective
        (ContinuousMonoidHom.id G) Function.surjective_id (MonoidHom.ker_id.trans he.symm))
  · intro hG
    apply le_bot_iff.mp
    exact fun _ hx ↦ proCResidualCore_le_ker_of_epimorphism (ContinuousMonoidHom.id G)
      Function.surjective_id hG hx

/-- For a finite discrete group, membership amounts to triviality
of its residual core. -/
theorem proCResidualCore_eq_bot_iff_mem [DiscreteTopology G] :
    proCResidualCore C G = ⊥ ↔ C G :=
  (proCResidualCore_eq_bot_iff hC).trans
    (hasOpenNormalBasisInClass_iff_mem_of_discrete hC)

end ProCGroups.ProC
