/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.GroupTheory.Goursat
public import Mathlib.Topology.Algebra.Group.Basic

/-!
# Closed subdirect products and their two kernels

A compatible partial solution to an embedding problem will be recorded
as a closed subgroup of the product projecting onto both factors.
The two kernels are the subgroups in Goursat's lemma.
-/

@[expose] public section

namespace ProCGroups.FreeProC.Characterization

universe u

variable {G H : Type u} [Group G] [Group H] [TopologicalSpace G] [TopologicalSpace H]
    {R T : Subgroup (G × H)}

/-- A closed subgroup projecting onto each factor. -/
structure IsClosedSubdirect (R : Subgroup (G × H)) : Prop where
  /-- The relation is closed in the product topology. -/
  closed : IsClosed (R : Set (G × H))
  /-- The projection to the first factor is onto. -/
  left : ∀ g : G, ∃ h : H, (g, h) ∈ R
  /-- The projection to the second factor is onto. -/
  right : ∀ h : H, ∃ g : G, (g, h) ∈ R

namespace IsClosedSubdirect

variable (hR : IsClosedSubdirect R)

include hR

/-- Surjectivity of the first projection. -/
theorem surjective_fst : Function.Surjective (Prod.fst ∘ R.subtype) := by
  intro g
  obtain ⟨h, hh⟩ := hR.left g
  exact ⟨⟨(g, h), hh⟩, rfl⟩

/-- Surjectivity of the second projection. -/
theorem surjective_snd : Function.Surjective (Prod.snd ∘ R.subtype) := by
  intro h
  obtain ⟨g, hg⟩ := hR.right h
  exact ⟨⟨(g, h), hg⟩, rfl⟩

/-- The left kernel is closed. -/
theorem closed_fst : IsClosed (R.goursatFst : Set G) := by
  have he : (R.goursatFst : Set G) = (fun g ↦ (g, (1 : H))) ⁻¹' (R : Set (G × H)) :=
    Set.ext fun _ ↦ Subgroup.mem_goursatFst
  rw [he]
  exact hR.closed.preimage (continuous_id.prodMk continuous_const)

/-- The right kernel is closed. -/
theorem closed_snd : IsClosed (R.goursatSnd : Set H) := by
  have he : (R.goursatSnd : Set H) = (fun h ↦ ((1 : G), h)) ⁻¹' (R : Set (G × H)) :=
    Set.ext fun _ ↦ Subgroup.mem_goursatSnd
  rw [he]
  exact hR.closed.preimage (continuous_const.prodMk continuous_id)

/-- Normality of the left kernel. -/
theorem normal_fst : R.goursatFst.Normal := Subgroup.normal_goursatFst hR.surjective_fst

/-- Normality of the right kernel. -/
theorem normal_snd : R.goursatSnd.Normal := Subgroup.normal_goursatSnd hR.surjective_snd

end IsClosedSubdirect

omit [TopologicalSpace G] [TopologicalSpace H]

/-- Refinement decreases the left kernel. -/
theorem goursatFst_mono (h : T ≤ R) : T.goursatFst ≤ R.goursatFst :=
  fun _ hx ↦ Subgroup.mem_goursatFst.mpr (h (Subgroup.mem_goursatFst.mp hx))

/-- Refinement decreases the right kernel. -/
theorem goursatSnd_mono (h : T ≤ R) : T.goursatSnd ≤ R.goursatSnd :=
  fun _ hx ↦ Subgroup.mem_goursatSnd.mpr (h (Subgroup.mem_goursatSnd.mp hx))

/-- The left kernel commutes with intersections. -/
theorem goursatFst_iInf {ι : Type*} (P : ι → Subgroup (G × H)) :
    (⨅ i, P i).goursatFst = ⨅ i, (P i).goursatFst := by
  ext g
  simp only [Subgroup.mem_iInf, Subgroup.mem_goursatFst]

/-- The right kernel commutes with intersections. -/
theorem goursatSnd_iInf {ι : Type*} (P : ι → Subgroup (G × H)) :
    (⨅ i, P i).goursatSnd = ⨅ i, (P i).goursatSnd := by
  ext h
  simp only [Subgroup.mem_iInf, Subgroup.mem_goursatSnd]

end ProCGroups.FreeProC.Characterization
