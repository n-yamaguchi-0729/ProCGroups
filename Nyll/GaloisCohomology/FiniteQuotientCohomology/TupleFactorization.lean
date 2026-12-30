/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.ProC.OpenNormalSubgroups.Basic
public import Nyll.ProCGroups.ProC.Quotients.LeftQuotientProjectionSections
public import Nyll.ProCGroups.Topologies.ContinuousMonoidHom

/-!
# Finite-quotient factorization of continuous functions of tuples

A single finite group quotient suffices for all coordinates of a
continuous discrete-valued function. Cover the compact set of pairs
with distinct values by the open sets on which one such quotient
distinguishes the tuples.
-/

@[expose] public section

noncomputable section

namespace ContinuousCohomology.FiniteQuotient

open ProCGroups.ContinuousMonoidHom (quotientMk)

universe u

variable {G : Type u} [Group G] [TopologicalSpace G]

/-- The finite quotient associated to an open normal subgroup of a compact group. -/
abbrev GroupAt (U : OpenNormalSubgroup G) := G ⧸ (U : Subgroup G)

/-- Project all coordinates to the same group quotient. -/
def tupleProjection (U : OpenNormalSubgroup G) {ι : Type*} (a : ι → G) : ι → GroupAt U :=
  quotientMk (U : Subgroup G) ∘ a

/-- Simultaneous projection of the coordinates is continuous. -/
theorem continuous_tupleProjection (U : OpenNormalSubgroup G) (ι : Type*) :
    Continuous (tupleProjection U (ι := ι)) :=
  continuous_pi fun i ↦ (quotientMk (U : Subgroup G)).continuous.comp (continuous_apply i)

/-- Tuples lift by choosing one representative per coordinate. -/
theorem tupleProjection_surjective (U : OpenNormalSubgroup G) (ι : Type*) :
    Function.Surjective (tupleProjection U (ι := ι)) := by
  intro a
  choose b hb using fun i ↦ QuotientGroup.mk'_surjective (U : Subgroup G) (a i)
  exact ⟨b, funext hb⟩

/-- Coordinatewise congruence survives passage to a coarser quotient. -/
theorem tupleProjection_eq_of_le {U V : OpenNormalSubgroup G} (h : V ≤ U)
    {ι : Type*} {a b : ι → G} (he : tupleProjection V a = tupleProjection V b) :
    tupleProjection U a = tupleProjection U b := by
  funext i
  exact QuotientGroup.eq.mpr (h (QuotientGroup.eq.mp (congrFun he i)))

variable [IsTopologicalGroup G] [CompactSpace G] [TotallyDisconnectedSpace G]

/-- A continuous function on a finite power with discrete target factors through
one finite quotient of the whole group, simultaneously in every coordinate. -/
theorem exists_tuple_factor {ι X : Type*} [Finite ι] [TopologicalSpace X] [DiscreteTopology X]
    (f : C(ι → G, X)) :
    ∃ U : OpenNormalSubgroup G, ∀ a b, tupleProjection U a = tupleProjection U b → f a = f b := by
  let K := {p : (ι → G) × (ι → G) | f p.1 ≠ f p.2}
  have hK : IsCompact K := by
    have hc : IsClosed K := (isClosed_discrete {p : X × X | p.1 ≠ p.2}).preimage
      ((f.continuous.comp continuous_fst).prodMk (f.continuous.comp continuous_snd))
    exact hc.isCompact
  let W (U : OpenNormalSubgroup G) :=
    {p : (ι → G) × (ι → G) | tupleProjection U p.1 ≠ tupleProjection U p.2}
  have ho (U) : IsOpen (W U) :=
    isOpen_ne_fun ((continuous_tupleProjection U ι).comp continuous_fst)
      ((continuous_tupleProjection U ι).comp continuous_snd)
  have hd : Directed (· ⊆ ·) W :=
    fun U V ↦ ⟨U ⊓ V, fun _ he hh ↦ he (tupleProjection_eq_of_le inf_le_left hh),
      fun _ he hh ↦ he (tupleProjection_eq_of_le inf_le_right hh)⟩
  have hcover : K ⊆ ⋃ U, W U := by
    rintro ⟨a, b⟩ hab
    obtain ⟨i, hi⟩ := Function.ne_iff.mp (show a ≠ b from fun h ↦ hab (congrArg f h))
    obtain ⟨U, hu⟩ := ProCGroups.ProC.exists_openNormalSubgroup_not_mem
      (show (a i)⁻¹ * b i ≠ 1 from fun h ↦ hi (inv_mul_eq_one.mp h))
    exact Set.mem_iUnion.mpr ⟨U, fun h ↦ hu (QuotientGroup.eq.mp (congrFun h i))⟩
  obtain ⟨U, hu⟩ := hK.elim_directed_cover W ho hcover hd
  exact ⟨U, fun a b he ↦ by_contra fun h ↦ hu (show (a, b) ∈ K from h) he⟩

end ContinuousCohomology.FiniteQuotient
