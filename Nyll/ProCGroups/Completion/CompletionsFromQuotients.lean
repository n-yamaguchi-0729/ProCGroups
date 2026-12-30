/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.Completion.ProCTopology
public import Nyll.ProCGroups.Completion.DenseQuotients
public import Nyll.ProCGroups.Completion.FiniteQuotientRecognition
public import Nyll.ProCGroups.Completion.SmallGroups

/-!
# Recognition of pro-C completions from abstract finite quotients

We pass from abstract quotients to continuous quotients using density.
No subgroup-closure assumption on the formation is needed.
-/

@[expose] public section

namespace ProCGroups.Completion

open FiniteGroupClass ProC

universe u

variable {C : FiniteGroupClass.{u}} (hC : C.Formation) {G H : Type u} [Group G] [Group H]

open FiniteGeneration Generation

/-- Finiteness of the set of admissible kernels of bounded index
passes from the source to the pro-`C` completion. -/
theorem small_completion
    (h : ∀ n : ℕ, Set.Finite {N : Subgroup G | hC.quotients.contains N ∧ N.index ≤ n}) :
    HasFiniteOpenNormalSubgroupsOfIndex (proCCompletion C hC G) := by
  intro n
  let ι := canonicalHom hC G
  refine Set.Finite.of_injOn (f := Subgroup.comap ι) ?_ ?_ (h n)
  · intro U hU
    obtain ⟨hu, ho, _, hn⟩ := hU
    let V : OpenNormalSubgroup (proCCompletion C hC G) := ⟨⟨U, ho⟩, hu⟩
    exact ⟨contains_comap_openNormal hC V,
      (index_comap ι (denseRange_canonicalHom hC G) (U := U) ho).le.trans hn.le⟩
  · intro U hu V hv hUV
    have hcomp := openSubgroup_comap_le_comap_iff ι (denseRange_canonicalHom hC G)
    exact le_antisymm ((hcomp ⟨U, hu.2.1⟩ ⟨V, hv.2.1⟩).mp hUV.le)
      ((hcomp ⟨V, hv.2.1⟩ ⟨U, hu.2.1⟩).mp hUV.ge)

/-- Equality of abstract `C`-quotients gives equality of continuous
finite quotients of the pro-`C` completions. -/
theorem sameFiniteQuotients_completion
    (h : ∀ (Q : Type u) [Group Q], C Q →
      ((∃ f : G →* Q, Function.Surjective f) ↔ ∃ f : H →* Q, Function.Surjective f)) :
    HasSameContinuousFiniteDiscreteQuotients (proCCompletion C hC G) (proCCompletion C hC H) := by
  intro Q _ _ _ _ _
  rw [exists_surjective_iff hC, exists_surjective_iff hC]
  exact and_congr_right (h Q)

/-- **Ribes–Zalesskii, Theorem 3.2.7.** For two groups with finitely
many admissible kernels of each bounded index, equality of finite
`C`-quotients determines the pro-`C` completions up to topological isomorphism. -/
theorem equiv_completion_of_same_quotients
    (hg : ∀ n : ℕ, Set.Finite {N : Subgroup G | hC.quotients.contains N ∧ N.index ≤ n})
    (hh : ∀ n : ℕ, Set.Finite {N : Subgroup H | hC.quotients.contains N ∧ N.index ≤ n})
    (hq : ∀ (Q : Type u) [Group Q], C Q →
      ((∃ f : G →* Q, Function.Surjective f) ↔ ∃ f : H →* Q, Function.Surjective f)) :
    Nonempty (proCCompletion C hC G ≃ₜ* proCCompletion C hC H) :=
  equiv_of_small_of_sameFiniteQuotients (small_completion hC hg) (small_completion hC hh)
    (sameFiniteQuotients_completion hC hq)

/-- A finitely generated abstract group gives a topologically finitely
generated pro-`C` completion. -/
theorem finitelyGenerated_completion [Group.FG G] :
    TopologicallyFinitelyGenerated (proCCompletion C hC G) := by
  obtain ⟨S, hs, hfin⟩ := Group.fg_iff.mp (inferInstance : Group.FG G)
  let ι := canonicalHom hC G
  refine ⟨(hfin.image ι).toFinset, ?_⟩
  rw [topologicallyGenerates_iff_dense, Set.Finite.coe_toFinset, ← MonoidHom.map_closure, hs,
    ← MonoidHom.range_eq_map]
  exact denseRange_canonicalHom hC G

/-- **Ribes–Zalesskii, Corollary 3.2.8**, for every formation and
requiring finite generation of only the first group. -/
theorem equiv_completion_of_fg_of_same_quotients [Group.FG G]
    (hq : ∀ (Q : Type u) [Group Q], C Q →
      ((∃ f : G →* Q, Function.Surjective f) ↔ ∃ f : H →* Q, Function.Surjective f)) :
    Nonempty (proCCompletion C hC G ≃ₜ* proCCompletion C hC H) :=
  (sameFiniteQuotients_iff_nonempty_equiv (finitelyGenerated_completion hC)).mp
    (sameFiniteQuotients_completion hC hq)

end ProCGroups.Completion
