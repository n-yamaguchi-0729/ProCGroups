/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.CompletedGroupAlgebra.ProfiniteModules.GroupActions.ActionRepresentations

/-!
# Continuous representations of finite abelian groups

The discrete topology on the automorphism group or endomorphism ring
gives equivalences between continuous representations and continuous
actions on a finite module (Ribes–Zalesskii, Exercise 5.3.4).
-/

@[expose] public section

noncomputable section

namespace CompletedGroupAlgebra

namespace GroupModule

variable (G R M : Type*) [Group G] [Ring R] [AddCommGroup M]
  [TopologicalSpace G] [TopologicalSpace R] [TopologicalSpace M]
  [DiscreteTopology M] [Finite M]

section Automorphisms

variable [TopologicalSpace (Multiplicative (AddAut M))]
  [DiscreteTopology (Multiplicative (AddAut M))]

/-- Continuity of an action by automorphisms is continuity of its
representation. -/
theorem continuousSMul_iff_continuous_toAddAut [DistribMulAction G M] :
    ContinuousSMul G M ↔ Continuous (DistribMulAction.toAddAut G M) := by
  let e : Multiplicative (AddAut M) → M → M := fun a ↦ a.toAdd
  have he : Function.Injective e :=
    fun _ _ h ↦ AddEquiv.ext (congrFun h)
  rw [continuous_iff_pointwise _ e he]
  exact ⟨fun h ↦ continuous_prod_of_discrete_right.mp h.continuous_smul,
    fun h ↦ ⟨continuous_prod_of_discrete_right.mpr h⟩⟩

/-- Continuous actions on a finite discrete abelian group correspond
bijectively to continuous homomorphisms into its automorphism group. -/
def continuousActionHomEquiv :
    {a : DistribMulAction G M // letI := a; ContinuousSMul G M} ≃
      {φ : G →* Multiplicative (AddAut M) // Continuous φ} :=
  (actionHomEquiv G M).subtypeEquiv fun a ↦
    letI := a
    continuousSMul_iff_continuous_toAddAut G M

end Automorphisms

variable [TopologicalSpace (AddMonoid.End M)] [DiscreteTopology (AddMonoid.End M)]

/-- Continuity of a module structure is continuity of the homomorphism
into the endomorphism ring. -/
theorem continuousSMul_iff_continuous_toAddMonoidEnd [Module R M] :
    ContinuousSMul R M ↔ Continuous (Module.toAddMonoidEnd R M) := by
  let e : AddMonoid.End M → M → M := fun a ↦ a
  have he : Function.Injective e :=
    fun _ _ h ↦ AddMonoidHom.ext (congrFun h)
  rw [continuous_iff_pointwise _ e he]
  exact ⟨fun h ↦ continuous_prod_of_discrete_right.mp h.continuous_smul,
    fun h ↦ ⟨continuous_prod_of_discrete_right.mpr h⟩⟩

/-- Continuous ring actions on a finite abelian group correspond bijectively
to continuous ring homomorphisms into its endomorphism ring. -/
def continuousModuleHomEquiv :
    {a : Module R M // letI := a; ContinuousSMul R M} ≃
      {φ : R →+* AddMonoid.End M // Continuous φ} :=
  (moduleHomEquiv R M).subtypeEquiv fun a ↦
    letI := a
    continuousSMul_iff_continuous_toAddMonoidEnd R M

end GroupModule

end CompletedGroupAlgebra
