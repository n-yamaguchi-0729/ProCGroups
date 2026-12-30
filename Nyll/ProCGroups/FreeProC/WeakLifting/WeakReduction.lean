/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.FreeProC.WeakLifting.FrattiniCovers
public import Nyll.ProCGroups.FreeProC.WeakLifting.Restriction

/-!
# Reduction of weak lifting to abelian chief kernels

Restrict each cover to a minimal closed supplement. A proper solution
for this Frattini cover yields the desired weak solution when composed
with the inclusion of the supplement.
-/

@[expose] public section

namespace ProCGroups.FreeProC.Characterization

open LocalWeight ProC

universe u

variable {G : Type u} [Group G] [TopologicalSpace G] [CompactSpace G] [T2Space G]
    {E : EpimorphismClass.{u}}

/-- The finite abelian minimal normal test suffices whenever the class
is admissible and stable under restriction to closed supplements. -/
theorem HasWeakLiftingProperty.of_abelianChief (hE : E.Admissible)
    (hr : E.StableUnderRestriction) (h : HasWeakLiftingProperty G E.abelianChief) :
    HasWeakLiftingProperty G E := by
  intro A _ _ _ _ _ _ B _ _ _ _ _ _ α hα he φ hφ
  obtain ⟨H, hmin, hk⟩ := Frattini.exists_frattini_cover α hα
  have hc : IsClosed (H : Set A) := hmin.1.1
  have : CompactSpace H := hc.isClosedEmbedding_subtypeVal.compactSpace
  let β := α.comp (ContinuousMonoidHom.subtype H)
  have hb : Function.Surjective β := by
    intro y
    have hy : y ∈ H.map α.toMonoidHom := hmin.1.2.symm ▸ Subgroup.mem_top y
    obtain ⟨x, hx, heq⟩ := hy
    exact ⟨⟨x, hx⟩, heq⟩
  obtain ⟨ψ, _, heq⟩ := h.proper_of_frattini hE hb (hr α hα he H hc hb) hk φ hφ
  exact ⟨(ContinuousMonoidHom.subtype H).comp ψ, heq⟩

/-- Restriction-stable admissible classes can be tested on finite
kernels for weak lifting. -/
theorem hasWeakLiftingProperty_iff_finiteKernel (hE : E.Admissible)
    (hr : E.StableUnderRestriction) :
    HasWeakLiftingProperty G E ↔ HasWeakLiftingProperty G E.finiteKernel :=
  ⟨fun h ↦ h.finiteKernel,
    fun h ↦ HasWeakLiftingProperty.of_abelianChief hE hr h.abelianChief⟩

/-- For the finite kernel test it suffices to test finite abelian
minimal normal kernels. -/
theorem hasWeakLiftingProperty_iff_abelianChief (hE : E.Admissible)
    (hr : E.StableUnderRestriction) :
    HasWeakLiftingProperty G E.finiteKernel ↔ HasWeakLiftingProperty G E.abelianChief :=
  ⟨fun h ↦ h.abelianChief,
    fun h ↦ HasWeakLiftingProperty.finiteKernel (h.of_abelianChief hE hr)⟩

end ProCGroups.FreeProC.Characterization
