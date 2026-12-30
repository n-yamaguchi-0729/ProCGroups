/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.ProC.OpenNormalSubgroups.ProCGroup
public import Mathlib.Topology.Compactness.Compact

/-!
# Uniform factorization along a compact parameter

A map to a discrete set factors in the first variable through a single
finite quotient of a pro-`C` group. Compactness of the parameter space
makes the same quotient work at all parameter values.
-/

@[expose] public section

namespace ProCGroups.ProC.HasOpenNormalBasisInClass

open Set

universe u

variable {C : FiniteGroupClass.{u}} {G : Type u} [Group G] [TopologicalSpace G]
  [ContinuousMul G] [CompactSpace G] {Y A : Type*} [TopologicalSpace Y] [CompactSpace Y]
  [TopologicalSpace A] [DiscreteTopology A]

/-- A common congruence for all the fibers of a continuous family of
locally constant maps on a compact pro-`C` group. -/
theorem uniform_on_product (hG : HasOpenNormalBasisInClass C G)
    {f : G × Y → A} (hf : Continuous f) :
    ∃ U : OpenNormalSubgroupInClass C G, ∀ g h : G, U.quotientProj g = U.quotientProj h →
      ∀ y, f (g, y) = f (h, y) := by
  let W : Set (G × G × Y) := {p | f (p.1 * p.2.1, p.2.2) = f p.2}
  have ho : IsOpen W := by
    let d : Set (A × A) := {p | p.1 = p.2}
    exact (isOpen_discrete d).preimage
      ((hf.comp ((continuous_fst.mul continuous_snd.fst).prodMk continuous_snd.snd)).prodMk
        (hf.comp continuous_snd))
  have hs : ({1} : Set G) ×ˢ univ ⊆ W := by
    rintro ⟨g, h, y⟩ ⟨(rfl : g = 1), _⟩
    change f (1 * h, y) = _
    rw [one_mul]
  obtain ⟨V, _, hV, _, h1, h₂, ht⟩ :=
    generalized_tube_lemma isCompact_singleton isCompact_univ ho hs
  obtain ⟨U, hu⟩ := hG.exists_openNormalSubgroupInClass_sub_open_nhds_of_one hV
    (h1 (mem_singleton _))
  refine ⟨U, fun g h he y ↦ ?_⟩
  have e : f (g / h * h, y) = f (h, y) :=
    ht (a := (g / h, h, y)) ⟨hu (OpenNormalSubgroupInClass.quotientProj_eq_quotientProj_iff.mp he),
      h₂ (mem_univ _)⟩
  rwa [div_mul_cancel] at e

/-- Descent to the quotient, with continuity in the parameter for
every residue class. -/
theorem factor_on_product (hG : HasOpenNormalBasisInClass C G)
    {f : G × Y → A} (hf : Continuous f) :
    ∃ (U : OpenNormalSubgroupInClass C G) (t : G ⧸ (U.val : Subgroup G) → Y → A),
      (∀ a, Continuous (t a)) ∧ ∀ g y, t (U.quotientProj g) y = f (g, y) := by
  obtain ⟨U, hu⟩ := hG.uniform_on_product hf
  choose r hr using U.quotientProj_surjective
  exact ⟨U, fun a y ↦ f (r a, y), fun _ ↦ hf.comp (continuous_const.prodMk continuous_id),
    fun g ↦ hu _ _ (hr (U.quotientProj g))⟩

end ProCGroups.ProC.HasOpenNormalBasisInClass
