/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.FiniteGroups.GeneratingLifts
public import Nyll.ProCGroups.FiniteGeneration.QuotientTuples
public import Nyll.ProCGroups.Topologies.ContinuousMonoidHom

/-!
# Lifting generators of profinite groups

The finite Gaschütz lemma gives a generating tuple modulo any open
normal subgroup. Correcting representatives in this subgroup gives the
exact images requested downstairs. Compactness finishes the argument.
-/

@[expose] public section

open Set

namespace ProCGroups.FiniteGeneration

open Generation ProC ProC.OpenNormalSubgroup

variable {G H ι : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [TotallyDisconnectedSpace G]
  [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [T2Space H] [Finite ι]

/-- **Ribes–Zalesskii, Proposition 2.5.4.** If a profinite group is generated
by a finite tuple, then any generating tuple of a continuous quotient,
indexed by the same finite set, has a generating lift. -/
theorem exists_generating_lift (φ : G →ₜ* H) (hφ : Function.Surjective φ)
    (hG : ∃ x : ι → G, TopologicallyGenerates (range x))
    (y : ι → H) (hy : TopologicallyGenerates (range y)) :
    ∃ x : ι → G, φ ∘ x = y ∧ TopologicallyGenerates (range x) := by
  have hc : IsClosed {x : ι → G | φ ∘ x = y} :=
    isClosed_eq (continuous_pi fun i ↦ φ.continuous.comp (continuous_apply i)) continuous_const
  apply (exists_generating_tuple_in_closed_iff hc).mpr
  intro U
  let V := OpenNormalSubgroup.map φ
    (ContinuousMonoidHom.isOpenMap_of_surjective_compact_t2 φ hφ) hφ U
  have hUV : (U : Subgroup G) ≤ (V : Subgroup H).comap φ.toMonoidHom :=
    fun a ha ↦ ⟨a, ha, rfl⟩
  let f := QuotientGroup.map (U : Subgroup G) (V : Subgroup H) φ.toMonoidHom hUV
  have hf : Function.Surjective f := by
    intro z
    obtain ⟨x, rfl⟩ := (quotientProj_surjective V).comp hφ z
    exact ⟨quotientProj U x, rfl⟩
  have hgen := topologicallyGenerates_range_comp_of_surjective
    (quotientProj V) (quotientProj_surjective V) y hy
  obtain ⟨a, ha, hgena⟩ := FiniteGroups.exists_generating_lift f hf
    (exists_generating_tuple_iff_quotients.mp hG U) (quotientProj V ∘ y)
    (topologicallyGenerates_iff_subgroupClosure_eq_top_of_discrete.mp hgen)
  have lift (i : ι) : ∃ x : G, φ x = y i ∧ quotientProj U x = a i := by
    obtain ⟨b, hb⟩ := quotientProj_surjective U (a i)
    have he : quotientProj V (y i) = quotientProj V (φ b) :=
      (congrFun ha i).symm.trans (congrArg f hb.symm)
    obtain ⟨u, hu, heq⟩ := quotientProj_eq_quotientProj_iff.mp he
    change φ u = y i / φ b at heq
    refine ⟨u * b, ?_, ?_⟩
    · rw [map_mul, heq, div_mul_cancel]
    · rw [map_mul, quotientProj_eq_one_iff.mpr hu, one_mul, hb]
  choose x hx hx' using lift
  refine ⟨x, funext hx, topologicallyGenerates_iff_subgroupClosure_eq_top_of_discrete.mpr ?_⟩
  rw [show quotientProj U ∘ x = a from funext hx']
  exact hgena

end ProCGroups.FiniteGeneration
