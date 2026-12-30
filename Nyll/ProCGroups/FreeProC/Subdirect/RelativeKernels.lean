/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.GroupTheory.QuotientGroup.Basic
public import Nyll.ProCGroups.FreeProC.Subdirect.Kernels

/-!
# Comparing the two kernel quotients after a refinement
-/

@[expose] public section

namespace ProCGroups.FreeProC.Characterization

universe u

variable {G H : Type u} [Group G] [Group H] [TopologicalSpace G] [TopologicalSpace H]
    {R T : Subgroup (G × H)}

namespace IsClosedSubdirect

variable (hT : IsClosedSubdirect T) (hle : T ≤ R)

include hT hle

/-- Intersecting the smaller relation with the product of the two
larger kernels gives another subdirect product. -/
theorem restrict_kernels :
    IsClosedSubdirect (T.comap (R.goursatFst.subtype.prodMap R.goursatSnd.subtype)) := by
  constructor
  · exact hT.closed.preimage ((continuous_subtypeVal.comp continuous_fst).prodMk
      (continuous_subtypeVal.comp continuous_snd))
  · intro g
    obtain ⟨y, hy⟩ := hT.left g.val
    have hm : y ∈ R.goursatSnd := by
      apply Subgroup.mem_goursatSnd.mpr
      have h := R.div_mem (hle hy) (Subgroup.mem_goursatFst.mp g.property)
      simpa only [Prod.div_def, div_self', div_one] using h
    exact ⟨⟨y, hm⟩, hy⟩
  · intro y
    obtain ⟨g, hg⟩ := hT.right y.val
    have hm : g ∈ R.goursatFst := by
      apply Subgroup.mem_goursatFst.mpr
      have h := R.div_mem (hle hg) (Subgroup.mem_goursatSnd.mp y.property)
      simpa only [Prod.div_def, div_self', div_one] using h
    exact ⟨⟨g, hm⟩, hg⟩

/-- A refinement gives isomorphic relative quotients in the two
coordinates. This is Goursat's lemma applied to the restricted relation. -/
theorem relative_quotient_equiv :
    letI := hT.normal_fst
    letI := hT.normal_snd
    Nonempty ((R.goursatFst ⧸ T.goursatFst.subgroupOf R.goursatFst) ≃*
      (R.goursatSnd ⧸ T.goursatSnd.subgroupOf R.goursatSnd)) := by
  let L := T.comap (R.goursatFst.subtype.prodMap R.goursatSnd.subtype)
  have hL := hT.restrict_kernels hle
  have := hL.normal_fst
  have := hL.normal_snd
  have := hT.normal_fst
  have := hT.normal_snd
  have hf : T.goursatFst.subgroupOf R.goursatFst = L.goursatFst := by
    ext
    rw [Subgroup.mem_subgroupOf, Subgroup.mem_goursatFst, Subgroup.mem_goursatFst]
    rfl
  have hs : T.goursatSnd.subgroupOf R.goursatSnd = L.goursatSnd := by
    ext
    rw [Subgroup.mem_subgroupOf, Subgroup.mem_goursatSnd, Subgroup.mem_goursatSnd]
    rfl
  obtain ⟨e, _⟩ := Subgroup.goursat_surjective hL.surjective_fst hL.surjective_snd
  exact ⟨(QuotientGroup.quotientMulEquivOfEq hf).trans
    (e.trans (QuotientGroup.quotientMulEquivOfEq hs.symm))⟩

/-- Finiteness of the refinement can be tested on either side. -/
theorem finite_relative_iff :
    Finite (R.goursatFst ⧸ T.goursatFst.subgroupOf R.goursatFst) ↔
      Finite (R.goursatSnd ⧸ T.goursatSnd.subgroupOf R.goursatSnd) := by
  have := hT.normal_fst
  have := hT.normal_snd
  obtain ⟨e⟩ := hT.relative_quotient_equiv hle
  exact ⟨fun _ ↦ Finite.of_equiv _ e.toEquiv, fun _ ↦ Finite.of_equiv _ e.symm.toEquiv⟩

end IsClosedSubdirect

end ProCGroups.FreeProC.Characterization
