/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.ProC.OpenNormalSubgroups.BasisAtOne
public import Mathlib.Topology.Algebra.PontryaginDual
public import Mathlib.Topology.Algebra.Nonarchimedean.Basic
public import Mathlib.GroupTheory.Torsion

/-!
# Locally constant circle-valued characters

On a group with a basis of open subgroups, a sufficiently small neighborhood
of the identity is mapped into an arc containing no nontrivial subgroup.
This works even when the source is nonabelian or noncompact.
-/

@[expose] public section

noncomputable section

namespace ProCGroups.Duality

variable {G : Type*} [Group G] [TopologicalSpace G]

/-- Every profinite group has a basis of open subgroups at the identity. -/
theorem nonarchimedean_of_profinite [IsTopologicalGroup G] [CompactSpace G]
    [TotallyDisconnectedSpace G] : NonarchimedeanGroup G where
  is_nonarchimedean _ h := by
    obtain ⟨V, hV, ho, h1⟩ := mem_nhds_iff.mp h
    obtain ⟨U, hU⟩ := ProC.exists_openNormalSubgroup_sub_open_nhds_of_one ho h1
    exact ⟨U.toOpenSubgroup, Set.Subset.trans hU hV⟩

/-- A discrete group has the trivial group as an open neighborhood of one. -/
theorem nonarchimedean_of_discrete [DiscreteTopology G] : NonarchimedeanGroup G where
  is_nonarchimedean _ h := by
    refine ⟨⟨⊥, isOpen_discrete _⟩, fun x hx ↦ ?_⟩
    exact (Subgroup.mem_bot.mp hx).symm ▸ mem_of_mem_nhds h

/-- A circle character on a nonarchimedean group has open kernel. -/
theorem isOpen_ker_character [NonarchimedeanGroup G] (χ : PontryaginDual G) :
    IsOpen (χ.toMonoidHom.ker : Set G) := by
  have ho := (Circle.isOpen_centeredArc (Real.pi / 2)).preimage χ.continuous
  have h1 : (1 : G) ∈ χ ⁻¹' Circle.centeredArc (Real.pi / 2) := by
    change χ 1 ∈ Circle.centeredArc (Real.pi / 2)
    rw [map_one, Circle.mem_centeredArc (div_le_self Real.pi_nonneg (by norm_num))]
    simpa only [Circle.coe_one, Complex.arg_one, abs_zero] using half_pos Real.pi_pos
  obtain ⟨U, hU⟩ := NonarchimedeanGroup.is_nonarchimedean _ (ho.mem_nhds h1)
  apply Subgroup.isOpen_mono (H₁ := U.toSubgroup) _ U.isOpen'
  intro g hg
  apply Circle.eq_one_of_forall_pow_mem_centeredArc_pi_div_two
  intro n _
  rw [← map_pow]
  exact hU (U.pow_mem hg n)

variable [IsTopologicalGroup G] [CompactSpace G] [TotallyDisconnectedSpace G]

/-- **Ribes–Zalesskii, Lemma 2.9.2(a).** The range of every continuous
circle character on a profinite group is finite. -/
theorem finite_character_range (χ : PontryaginDual G) : Finite χ.toMonoidHom.range := by
  have : NonarchimedeanGroup G := nonarchimedean_of_profinite
  have := χ.toMonoidHom.ker.quotient_finite_of_isOpen (isOpen_ker_character χ)
  exact Finite.of_equiv _ (QuotientGroup.quotientKerEquivRange χ.toMonoidHom).toEquiv

/-- **Ribes–Zalesskii, Theorem 2.9.6(b).** The dual of a profinite group is
a torsion group. Its topology is discrete by compactness of the source. -/
theorem dualGroup_torsion_of_profinite : IsMulTorsion (PontryaginDual G) := by
  intro χ
  have := finite_character_range χ
  refine isOfFinOrder_iff_pow_eq_one.mpr ⟨Nat.card χ.toMonoidHom.range, Nat.card_pos, ?_⟩
  apply PontryaginDual.ext
  intro x
  let y := χ.toMonoidHom.rangeRestrict x
  refine (pow_apply (F := G →ₜ* Circle) χ (Nat.card χ.toMonoidHom.range) x).trans ?_
  exact (map_pow χ.toMonoidHom.range.subtype y _).symm.trans
    ((congrArg χ.toMonoidHom.range.subtype pow_card_eq_one').trans (map_one _))

end ProCGroups.Duality
