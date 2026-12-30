/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.FreeProC.Lifting.Properties
public import Nyll.ProCGroups.ProC.MaximalQuotients.Definitions

/-!
# Weak lifting on a maximal pro-C quotient

Both arrows out of the source factor through its maximal pro-C
quotient when the cover and the base are pro-C. The factorization
preserves surjectivity of the prescribed map.
-/

@[expose] public section

namespace ProCGroups.ProC

open FreeProC.Characterization FreeProC.Characterization.EpimorphismClass

universe u

variable {C : FiniteGroupClass.{u}} {G Q : Type u} [Group G] [Group Q]
  [TopologicalSpace G] [TopologicalSpace Q] [IsTopologicalGroup G] [IsTopologicalGroup Q]
  [CompactSpace Q] [T2Space Q] [TotallyDisconnectedSpace Q] {π : G →* Q}

/-- Passing to the maximal pro-C quotient preserves and reflects
weak solvability of every embedding problem in pro-C groups. -/
theorem IsMaximalProCQuotient.weakLifting_iff (hπ : IsMaximalProCQuotient C π) :
    HasWeakLiftingProperty Q (proC C) ↔ HasWeakLiftingProperty G (proC C) := by
  let q : G →ₜ* Q := ⟨π, hπ.continuous_π⟩
  constructor
  · intro h E _ _ _ _ _ _ B _ _ _ _ _ _ α hα he φ hφ
    obtain ⟨f, ⟨hf, heq⟩, _⟩ := hπ.existsUnique_lift he.2 φ.toMonoidHom φ.continuous
    have hs : Function.Surjective f := by
      intro b
      obtain ⟨g, rfl⟩ := hφ b
      exact ⟨π g, DFunLike.congr_fun heq g⟩
    obtain ⟨s, hsec⟩ := h α hα he ⟨f, hf⟩ hs
    refine ⟨s.comp q, ContinuousMonoidHom.ext fun g ↦ ?_⟩
    exact (DFunLike.congr_fun hsec (π g)).trans (DFunLike.congr_fun heq g)
  intro h E _ _ _ _ _ _ B _ _ _ _ _ _ α hα he φ hφ
  obtain ⟨s, hsec⟩ := h α hα he (φ.comp q) (hφ.comp hπ.surjective_π)
  obtain ⟨f, ⟨hf, heq⟩, _⟩ := hπ.existsUnique_lift he.1 s.toMonoidHom s.continuous
  refine ⟨⟨f, hf⟩, ContinuousMonoidHom.ext fun x ↦ ?_⟩
  obtain ⟨g, rfl⟩ := hπ.surjective_π x
  exact (congrArg α (DFunLike.congr_fun heq g)).trans (DFunLike.congr_fun hsec g)

end ProCGroups.ProC
