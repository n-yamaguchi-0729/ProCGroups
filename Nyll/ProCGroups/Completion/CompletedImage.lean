/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.Completion.Map
public import Nyll.ProCGroups.Completion.DenseQuotients

/-!
# Images of maps on pro-C completions
-/

@[expose] public section

namespace ProCGroups.Completion

open FiniteGroupClass ProC

universe u

variable {C : FiniteGroupClass.{u}} (hC : C.Formation) {G H : Type u} [Group G] [Group H]

variable (f : G →* H) (hf : @Continuous G H (proCTopology hC G) (proCTopology hC H) f)

/-- **Ribes–Zalesskii, Lemma 3.2.4.** The image of a homomorphism on
completions is the closure of the image of the original homomorphism
in the completion of the target. -/
theorem range_completionMap :
    (completionMap hC f hf).toMonoidHom.range =
      (f.range.map (canonicalHom hC H)).topologicalClosure := by
  let F := completionMap hC f hf
  let S := f.range.map (canonicalHom hC H)
  apply le_antisymm
  · rintro _ ⟨x, rfl⟩
    apply (denseRange_canonicalHom hC G).induction_on (p := fun x ↦ F x ∈ S.topologicalClosure)
      x (S.isClosed_topologicalClosure.preimage F.continuous)
    intro a
    exact S.le_topologicalClosure
      ⟨f a, ⟨a, rfl⟩, (completionMap_apply hC f hf a).symm⟩
  · apply Subgroup.topologicalClosure_minimal
    · rintro _ ⟨_, ⟨a, rfl⟩, rfl⟩
      exact ⟨canonicalHom hC G a, completionMap_apply hC f hf a⟩
    · exact (isCompact_range F.continuous).isClosed

/-- Normality of the image is preserved by completion. -/
theorem normal_range_completionMap (hn : f.range.Normal) :
    (completionMap hC f hf).toMonoidHom.range.Normal := by
  rw [range_completionMap]
  exact normal_closure_map _ (denseRange_canonicalHom hC H) _

/-- A surjective homomorphism induces a surjective map on completions. -/
theorem surjective_completionMap {f : G →* H} (hs : Function.Surjective f) :
    Function.Surjective (completionMap hC f (continuous_of_surjective hC hs)) := by
  change Function.Surjective
    (completionMap hC f (continuous_of_surjective hC hs)).toMonoidHom
  rw [← MonoidHom.range_eq_top, range_completionMap, MonoidHom.range_eq_top.mpr hs,
    Subgroup.map_top]
  exact top_unique fun y _ ↦ denseRange_canonicalHom hC H y

end ProCGroups.Completion
