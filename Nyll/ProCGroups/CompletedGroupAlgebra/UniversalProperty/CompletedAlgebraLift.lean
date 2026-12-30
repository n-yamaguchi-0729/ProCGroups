/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.CompletedGroupAlgebra.UniversalProperty.ProfiniteModule

/-!
# Extending continuous representations to completed group algebras

The existing free profinite-module property supplies a continuous linear map. Density then
proves multiplicativity from its values on actual group-like elements. No algebra-extension
property is added as an assumption.
-/

@[expose] public section

noncomputable section

namespace CompletedGroupAlgebra

universe u v w

variable (R : Type u) [CommRing R] [TopologicalSpace R] [IsTopologicalRing R]
variable (G : Type v) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

/-- A closed property stable under linear combinations follows from the group-like elements. -/
theorem completedGroupAlgebra_induction_closed
    (P : CompletedGroupAlgebraCarrier R G → Prop) (hclosed : IsClosed {x | P x})
    (hof : ∀ g, P (completedGroupAlgebraOf R G g)) (hzero : P 0)
    (hadd : ∀ a b, P a → P b → P (a + b))
    (hsmul : ∀ (r : R) a, P a → P (r • a)) (x : CompletedGroupAlgebraCarrier R G) : P x := by
  have hs : (Submodule.span R (Set.range (completedGroupAlgebraOf R G)) :
      Set (CompletedGroupAlgebraCarrier R G)) ⊆ {x | P x} := by
    intro a ha
    exact Submodule.span_induction (by rintro _ ⟨g, rfl⟩; exact hof g) hzero
      (fun a b _ _ ha hb => hadd a b ha hb) (fun r a _ ha => hsmul r a ha) ha
  have hc := closure_minimal hs hclosed
  rw [completedGroupAlgebraOf_dense_span] at hc
  exact hc (Set.mem_univ x)

variable [CompactSpace R] [T2Space R] [TotallyDisconnectedSpace R]
variable [CompactSpace G] [TotallyDisconnectedSpace G]
variable (S : Type w) [CommRing S] [TopologicalSpace S] [IsTopologicalRing S]
variable [CompactSpace S] [T2Space S] [TotallyDisconnectedSpace S]
variable [Algebra R S] [ContinuousSMul R S]

/-- A continuous multiplicative representation into a profinite algebra extends to the
actual completed group algebra as a continuous algebra homomorphism. -/
theorem exists_continuous_completedGroupAlgebraLift (f : G →* S) (hf : Continuous f) :
    ∃ F : CompletedGroupAlgebraCarrier R G →ₐ[R] S,
      Continuous F ∧ ∀ g, F (completedGroupAlgebraOf R G g) = f g := by
  let coeff : ProfiniteCommRing :=
    { toProfinite := Profinite.of R
      commRing := inferInstance
      isTopologicalRing := inferInstance }
  let target : ProfiniteModule coeff.toProfiniteRing :=
    { toProfinite := Profinite.of S
      addCommGroup := inferInstance
      module := by
        change Module R S
        infer_instance
      isTopologicalAddGroup := inferInstance
      continuousSMul := by
        change ContinuousSMul R S
        infer_instance }
  have h := completedGroupAlgebraOf_hasFreeLiftTo coeff (ProfiniteGrp.of G) target
  change ∀ f : G → S, Continuous f →
    ∃! L : CompletedGroupAlgebraCarrier R G →L[R] S,
      ∀ g, L (completedGroupAlgebraOf R G g) = f g at h
  obtain ⟨L, hL, _⟩ := h f hf
  have hmul_basis : ∀ g : G, ∀ b : CompletedGroupAlgebraCarrier R G,
      L (completedGroupAlgebraOf R G g * b) = f g * L b := by
    intro g b
    apply completedGroupAlgebra_induction_closed R G
      (fun b => L (completedGroupAlgebraOf R G g * b) = f g * L b)
    · exact isClosed_eq (L.continuous.comp (continuous_const.mul continuous_id))
        (continuous_const.mul L.continuous)
    · intro h
      rw [← completedGroupAlgebraOf_mul, hL, hL, map_mul]
    · rw [mul_zero, map_zero, mul_zero]
    · intro a b ha hb
      rw [mul_add, map_add, ha, hb, map_add, mul_add]
    · intro r a ha
      rw [mul_smul_comm, map_smul, ha, map_smul, mul_smul_comm]
  have hmul : ∀ a b : CompletedGroupAlgebraCarrier R G, L (a * b) = L a * L b := by
    intro a b
    apply completedGroupAlgebra_induction_closed R G (fun a => L (a * b) = L a * L b)
    · exact isClosed_eq (L.continuous.comp (continuous_id.mul continuous_const))
        (L.continuous.mul continuous_const)
    · intro g
      rw [hmul_basis, hL]
    · rw [zero_mul, map_zero, zero_mul]
    · intro a c ha hc
      rw [add_mul, map_add, ha, hc, map_add, add_mul]
    · intro r a ha
      rw [smul_mul_assoc, map_smul, ha, map_smul, smul_mul_assoc]
  have hOne : L 1 = 1 := by
    rw [← completedGroupAlgebraOf_one R G, hL, map_one]
  refine ⟨{ toFun := L
            map_zero' := map_zero L
            map_one' := hOne
            map_add' := map_add L
            map_mul' := hmul
            commutes' := ?_ }, L.continuous, hL⟩
  intro r
  rw [Algebra.algebraMap_eq_smul_one, map_smul, hOne, Algebra.algebraMap_eq_smul_one]

end CompletedGroupAlgebra
