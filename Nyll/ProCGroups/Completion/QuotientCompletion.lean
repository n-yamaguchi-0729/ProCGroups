/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.Completion.RightExact
public import Nyll.ProCGroups.Order.ProcyclicQuotients

/-!
# Completion commutes with quotient by an arbitrary normal subgroup

Inside the completion one divides by the closure of the image of the
normal subgroup. The formation need not be hereditary.
-/

@[expose] public section

noncomputable section

namespace ProCGroups.Completion

open FiniteGroupClass

universe u

variable {C : FiniteGroupClass.{u}} (hC : C.Formation) {G : Type u} [Group G] (N : Subgroup G)
    [N.Normal]

/-- The kernel of the canonical map from the completion to the
completion of the quotient. -/
theorem ker_quotient_completionMap :
    (completionMap hC (QuotientGroup.mk' N)
      (continuous_of_surjective hC (QuotientGroup.mk'_surjective N))).toMonoidHom.ker =
        (N.map (canonicalHom hC G)).topologicalClosure := by
  rw [ker_completionMap_of_surjective hC (QuotientGroup.mk'_surjective N),
    QuotientGroup.ker_mk']

/-- The quotient of the completion by the closure of the image of
`N` is canonically the completion of `G / N`. -/
def quotientCompletionEquiv :
    letI := normal_closure_map _ (denseRange_canonicalHom hC G) N
    (proCCompletion C hC G ⧸ (N.map (canonicalHom hC G)).topologicalClosure) ≃ₜ*
      proCCompletion C hC (G ⧸ N) :=
  letI := normal_closure_map _ (denseRange_canonicalHom hC G) N
  ContinuousMonoidHom.quotientContinuousMulEquivOfSurjective _
    (surjective_completionMap hC (QuotientGroup.mk'_surjective N))
    (ker_quotient_completionMap hC N)

/-- The quotient equivalence agrees with the quotient homomorphism
on the canonical image. -/
theorem quotientCompletionEquiv_mk (x : G) :
    letI := normal_closure_map _ (denseRange_canonicalHom hC G) N
    quotientCompletionEquiv hC N
      (QuotientGroup.mk' (N.map (canonicalHom hC G)).topologicalClosure (canonicalHom hC G x)) =
      canonicalHom hC (G ⧸ N) (QuotientGroup.mk' N x) := by
  have := normal_closure_map _ (denseRange_canonicalHom hC G) N
  exact (ContinuousMonoidHom.quotientContinuousMulEquivOfSurjective_mk _
    (surjective_completionMap hC (QuotientGroup.mk'_surjective N))
    (ker_quotient_completionMap hC N) (canonicalHom hC G x)).trans
      (completionMap_apply hC (QuotientGroup.mk' N) _ x)

end ProCGroups.Completion
