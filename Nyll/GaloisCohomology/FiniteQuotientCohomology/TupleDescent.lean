/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.GaloisCohomology.FiniteQuotientCohomology.CochainInflation

/-!
# Equivariant descent of a finite-stage tuple

Whenever a homogeneous tuple factors through the vertices of a
finite quotient, its values automatically lie in the corresponding
fixed submodule. Equivariance then descends to the quotient group.
-/

@[expose] public section

noncomputable section

namespace ContinuousCohomology.FiniteQuotient

open ProCGroups.ContinuousMonoidHom (quotientMk)

universe u

variable {G : Type u} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G]

open CategoryTheory ContRepresentation TopRep
open ProCGroups.Categorical (quotientMapOfLECont)

attribute [local instance] TopRep.integralModuleOfRepresentation

variable (A : TopRep.{u} ℤ G)

variable (U : OpenNormalSubgroup G) {ι : Type*}

omit [IsTopologicalGroup G] in
/-- Projection of tuples intertwines simultaneous left translation. -/
theorem tupleProjection_mul (g : G) (a : ι → G) :
    tupleProjection U (fun i ↦ g * a i) =
      fun i ↦ quotientMk (U : Subgroup G) g * tupleProjection U a i :=
  funext fun i ↦ map_mul (quotientMk (U : Subgroup G)) g (a i)

variable (f : C(ι → G, A))
  (he : ∀ (g : G) (a : ι → G), f (fun i ↦ g * a i) = A.ρ g (f a))
  (hf : ∀ a b, tupleProjection U a = tupleProjection U b → f a = f b)

include he hf

omit [IsTopologicalGroup G] in
/-- If a tuple factors through the quotient, its values are fixed by the kernel. -/
theorem tuple_mem_fixed (a : ι → G) : f a ∈ subgroupFixed A (U : Subgroup G) := by
  intro g
  change A.ρ g.val (f a) = f a
  rw [← he]
  apply hf
  have hg : quotientMk (U : Subgroup G) g.val = 1 :=
    (QuotientGroup.eq_one_iff g.val).mpr g.property
  rw [tupleProjection_mul, hg]
  exact funext fun i ↦ one_mul _

/-- Descent of a continuous equivariant tuple into the quotient representation. -/
theorem exists_descended_tuple [Finite ι] :
    ∃ z : C(ι → GroupAt U, coefficient A U),
      (∀ a, (z (tupleProjection U a)).val = f a) ∧
      ∀ (g : GroupAt U) (a : ι → GroupAt U),
        z (fun i ↦ g * a i) = (coefficient A U).ρ g (z a) := by
  choose s hs using tupleProjection_surjective U ι
  let z : C(ι → GroupAt U, coefficient A U) :=
    ⟨fun a ↦ ⟨f (s a), tuple_mem_fixed A U f he hf (s a)⟩, continuous_of_discreteTopology⟩
  have hz (a) : (z (tupleProjection U a)).val = f a := hf _ _ (hs _)
  refine ⟨z, hz, ?_⟩
  intro g a
  obtain ⟨k, rfl⟩ := QuotientGroup.mk'_surjective (U : Subgroup G) g
  obtain ⟨b, rfl⟩ := tupleProjection_surjective U ι a
  apply Subtype.ext
  change (z (fun i ↦ quotientMk (U : Subgroup G) k * tupleProjection U b i)).val =
    A.ρ k (z (tupleProjection U b)).val
  rw [← tupleProjection_mul, hz, hz, he]

end ContinuousCohomology.FiniteQuotient
