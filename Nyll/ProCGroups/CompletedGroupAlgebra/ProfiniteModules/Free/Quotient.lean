/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.CompletedGroupAlgebra.ProfiniteModules.Free.ProductEquivalence
public import Nyll.ProCGroups.CompletedGroupAlgebra.ProfiniteModules.CompactModuleQuotient

/-!
# Quotients of convergent free profinite modules

A generating set converging to zero gives a continuous linear surjection
from a power of the ring. The one-point model therefore gives a presentation
as a quotient of a convergent free profinite module (Ribes–Zalesskii,
Lemma 5.2.5(c)).
-/

@[expose] public section

noncomputable section

namespace CompletedGroupAlgebra

namespace FreeModule

universe v

variable (R : Type*) [Ring R] [TopologicalSpace R] [IsTopologicalRing R] [CompactSpace R]
  (N : Type v) [AddCommGroup N] [Module R N] [TopologicalSpace N]
variable [IsTopologicalAddGroup N] [ContinuousSMul R N] [CompactSpace N] [T2Space N]
  [TotallyDisconnectedSpace N]

/-- A profinite module is the continuous linear image of a power of the
coefficient ring indexed by a subset of the module. -/
theorem exists_product_surjection :
    ∃ S : Set N, ∃ f : (S → R) →L[R] N, Function.Surjective f ∧
      ∀ s : S, f (productBasis R S s) = s.val := by
  obtain ⟨S, hs, hc⟩ := profiniteModule_hasGeneratingSetConvergingToZero R N
  let j : S → N := Subtype.val
  have hj : MapConvergesToZero j := hc.subtype_val
  have hd : Dense (Submodule.span R (Set.range j) : Set N) := by
    rw [dense_iff_closure_eq, show Set.range j = S from Subtype.range_val]
    exact hs
  exact ⟨S, productLift R j hj, surjective_of_dense_generators _ j hd
    (fun s ↦ ⟨productBasis R S s, productLift_basis R j hj s⟩), productLift_basis R j hj⟩

/-- Closed-submodule quotient presentation in the product model. -/
theorem exists_product_quotient :
    ∃ S : Set N, ∃ K : Submodule R (S → R), IsClosed (K : Set (S → R)) ∧
      Nonempty (((S → R) ⧸ K) ≃L[R] N) := by
  obtain ⟨S, f, hf, _⟩ := exists_product_surjection R N
  exact ⟨S, exists_closed_quotient_equiv f hf⟩

variable [T2Space R] [TotallyDisconnectedSpace R]

/-- Every profinite module is a quotient of a free profinite module on a set
converging to zero, in the pointed one-point compactification model. -/
theorem exists_convergent_quotient :
    ∃ S : Type v, ∃ _ : TopologicalSpace S, ∃ _ : DiscreteTopology S,
      ∃ K : Submodule R (Convergent R S), IsClosed (K : Set (Convergent R S)) ∧
        Nonempty ((Convergent R S ⧸ K) ≃L[R] N) := by
  obtain ⟨S, f, hf, _⟩ := exists_product_surjection R N
  let _ : TopologicalSpace S := ⊥
  have hd : DiscreteTopology S := ⟨rfl⟩
  let e := productEquiv R S
  exact ⟨S, inferInstance, hd, exists_closed_quotient_equiv (f.comp e.toContinuousLinearMap)
    (hf.comp e.surjective)⟩

end FreeModule

end CompletedGroupAlgebra
