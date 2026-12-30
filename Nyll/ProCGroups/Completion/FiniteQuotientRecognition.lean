/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.Completion.SameFiniteQuotients

/-!
# Recognizing a profinite group from its finite quotients

A finitely generated profinite group is distinguished by its finite quotients
among all profinite groups. In particular finite generation of the second
group follows from the comparison of finite quotients.
-/

@[expose] public section

namespace ProCGroups.Completion

open FiniteGeneration

universe u

variable {G H : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [Group H] [TopologicalSpace H] [IsTopologicalGroup H]

omit [IsTopologicalGroup G] [IsTopologicalGroup H] in
/-- An isomorphism preserves the collection of finite continuous quotients. -/
theorem sameFiniteQuotients_of_equiv (e : G ≃ₜ* H) :
    HasSameContinuousFiniteDiscreteQuotients G H := by
  intro Q _ _ _ _ _
  constructor
  · rintro ⟨p, hp⟩
    exact ⟨p.comp ⟨e.symm.toMonoidHom, e.symm.continuous⟩, hp.comp e.symm.surjective⟩
  · rintro ⟨p, hp⟩
    exact ⟨p.comp ⟨e.toMonoidHom, e.continuous⟩, hp.comp e.surjective⟩

/-- **Ribes–Zalesskii, Theorem 3.2.9.** Only the first profinite group needs
to be finitely generated. -/
theorem sameFiniteQuotients_iff_nonempty_equiv
    [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G]
    [CompactSpace H] [T2Space H] [TotallyDisconnectedSpace H]
    (hG : TopologicallyFinitelyGenerated G) :
    HasSameContinuousFiniteDiscreteQuotients G H ↔ Nonempty (G ≃ₜ* H) := by
  refine ⟨fun h ↦ ?_, fun ⟨e⟩ ↦ sameFiniteQuotients_of_equiv e⟩
  obtain ⟨f, hf⟩ :=
    exists_surj_continuousMonoidHom_between_profiniteGroups_of_sameContinuousFiniteDiscreteQuotients
      hG h
  have hH := topologicallyFinitelyGenerated_of_continuousSurjective f hf hG
  exact topologicallyFinitelyGenerated_profiniteGroups_iso_of_sameContinuousFiniteQuotients hG hH h

end ProCGroups.Completion
