/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.GaloisCohomology.Dimension.PrimaryCriterion
public import Nyll.GaloisCohomology.Dimension.KernelSequence

/-!
# Right exactness in top degree

Surjectivity on coefficients gives surjectivity on cohomology in
degree n when the kernel is p-primary and the p-dimension is at most n.
-/

@[expose] public section

namespace ContinuousCohomology

open CategoryTheory TopRep ContRepresentation AddCommGroup

universe u

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {p : ℕ} [Fact p.Prime]

attribute [local instance] TopRep.integralModuleOfRepresentation

variable [CompactSpace G] {n : ℕ} {A B : TopRep.{u} ℤ G}
    [DiscreteTopology A] [DiscreteTopology B]

/-- In top degree the obstruction to lifting a class through a
surjection with p-primary kernel vanishes. -/
theorem surjective_top_map_of_primary_kernel (hd : pDimension G p ≤ n)
    (f : A ⟶ B) (hf : Function.Surjective f)
    (hA : Continuous (fun t : G × A ↦ A.ρ t.1 t.2))
    (ht : primaryComponent (coefficientKernel f) p = ⊤) :
    Function.Surjective (map (ContinuousMonoidHom.id G) f n) := by
  have hK := invariantSubmoduleTopRep_action_continuous ℤ G A _ (coefficientMapKer_invariant f) hA
  have hz := (pDimension_le_iff_primary Fact.out n).mp hd (n + 1)
    (Nat.cast_lt.mpr n.lt_succ_self) (coefficientKernel f) hK ht
  intro z
  exact exists_continuousCohomology_preimage_of_connecting_eq_zero (coefficientKernelSequence f)
    (coefficientKernelSequence_shortExact f hf hA) n z (hz _)

/-- Top-degree continuous cohomology preserves surjections of
discrete p-primary coefficients, including infinite modules. -/
theorem surjective_top_map_of_primary (hd : pDimension G p ≤ n)
    (f : A ⟶ B) (hf : Function.Surjective f)
    (hA : Continuous (fun t : G × A ↦ A.ρ t.1 t.2)) (ht : primaryComponent A p = ⊤) :
    Function.Surjective (map (ContinuousMonoidHom.id G) f n) := by
  apply surjective_top_map_of_primary_kernel hd f hf hA
  let W := LinearMap.ker f.hom.toContinuousLinearMap.toLinearMap
  exact primaryComponent_eq_top_of_injective W.subtype.toAddMonoidHom Subtype.val_injective ht

end ContinuousCohomology
