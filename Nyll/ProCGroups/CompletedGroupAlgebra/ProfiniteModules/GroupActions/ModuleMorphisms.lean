/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.CompletedGroupAlgebra.ProfiniteModules.GroupActions.Restriction

/-!
# Morphisms of modules over completed group algebras

A continuous additive map between two such modules is linear precisely
when it respects the two restricted actions. The same density argument
tests invariance of closed subgroups.
-/

@[expose] public section

noncomputable section

namespace CompletedGroupAlgebra

namespace GroupAction

variable {R : Type*} [CommRing R] [TopologicalSpace R] [IsTopologicalRing R]
  {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
variable {M N : Type*} [AddCommGroup M] [AddCommGroup N] [TopologicalSpace M]
  [TopologicalSpace N] [T2Space N] [Module (CompletedGroupAlgebraCarrier R G) M]
  [Module (CompletedGroupAlgebraCarrier R G) N]
  [ContinuousSMul (CompletedGroupAlgebraCarrier R G) M]
  [ContinuousSMul (CompletedGroupAlgebraCarrier R G) N]

/-- Linearity over the completed algebra can be tested on coefficients and
group elements. -/
theorem linear_iff (f : M →ₜ+ N) :
    (∀ a : CompletedGroupAlgebraCarrier R G, ∀ x : M, f (a • x) = a • f x) ↔
      (∀ r : R, ∀ x : M, f (algebraMap R (CompletedGroupAlgebraCarrier R G) r • x) =
        algebraMap R (CompletedGroupAlgebraCarrier R G) r • f x) ∧
      ∀ g : G, ∀ x : M, f (completedGroupAlgebraOf R G g • x) =
        completedGroupAlgebraOf R G g • f x := by
  constructor
  · exact fun h ↦ ⟨fun _ ↦ h _, fun _ ↦ h _⟩
  · rintro ⟨hr, hg⟩ a x
    apply completedGroupAlgebra_induction_closed R G (fun b ↦ f (b • x) = b • f x)
    · exact isClosed_eq (f.continuous.comp (continuous_id.smul continuous_const))
        (continuous_id.smul continuous_const)
    · exact fun g ↦ hg g x
    · rw [zero_smul, map_zero, zero_smul]
    · intro b c hb hc
      rw [add_smul, map_add, hb, hc, add_smul]
    · intro r b hb
      rw [Algebra.smul_def, mul_smul, hr, hb, mul_smul]

/-- A closed additive subgroup is a completed submodule if it is stable
under coefficients and group elements. -/
theorem stable_iff {H : AddSubgroup M} (hc : IsClosed (H : Set M)) :
    (∀ a : CompletedGroupAlgebraCarrier R G, ∀ x ∈ H, a • x ∈ H) ↔
      (∀ r : R, ∀ x ∈ H, algebraMap R (CompletedGroupAlgebraCarrier R G) r • x ∈ H) ∧
      ∀ g : G, ∀ x ∈ H, completedGroupAlgebraOf R G g • x ∈ H := by
  constructor
  · exact fun h ↦ ⟨fun _ ↦ h _, fun _ ↦ h _⟩
  · rintro ⟨hr, hg⟩ a x hx
    apply completedGroupAlgebra_induction_closed R G (fun b ↦ b • x ∈ H)
    · exact hc.preimage (continuous_id.smul continuous_const)
    · exact fun g ↦ hg g x hx
    · rw [zero_smul]
      exact H.zero_mem
    · intro b c hb hc
      rw [add_smul]
      exact H.add_mem hb hc
    · intro r b hb
      rw [Algebra.smul_def, mul_smul]
      exact hr r _ hb

end GroupAction

end CompletedGroupAlgebra
