/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.FreeProC.Lifting.Admissible

/-!
# Kernels allowed by an admissible class

The downward closure of the kernels is convenient when alternating
between the two projections of a subdirect product.
-/

@[expose] public section

namespace ProCGroups.FreeProC.Characterization

open LocalWeight ProC

universe u

namespace EpimorphismClass

variable {G : Type u} [Group G] [TopologicalSpace G] {E : EpimorphismClass.{u}}
    {M N : Subgroup G}

/-- Some epimorphism in the class kills the given subgroup. -/
def AllowsKernel (E : EpimorphismClass.{u}) (N : Subgroup G) : Prop :=
  ∃ (Q : ProfiniteGrp.{u}) (q : G →ₜ* Q), Function.Surjective q ∧ E.Mem q ∧
    N ≤ q.toMonoidHom.ker

/-- An allowed kernel can be replaced by any smaller subgroup. -/
theorem AllowsKernel.mono (h : E.AllowsKernel N) (hle : M ≤ N) : E.AllowsKernel M := by
  obtain ⟨Q, q, hq, he, hk⟩ := h
  exact ⟨Q, q, hq, he, hle.trans hk⟩

/-- The kernel of a member is allowed. -/
theorem allowsKernel_ker {B : Type u} [Group B] [TopologicalSpace B] [IsTopologicalGroup B]
    [CompactSpace B] [T2Space B] [TotallyDisconnectedSpace B]
    {q : G →ₜ* B} (hq : Function.Surjective q) (he : E.Mem q) :
    E.AllowsKernel q.toMonoidHom.ker :=
  ⟨ProfiniteGrp.of B, q, hq, he, le_rfl⟩

variable [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
    [TotallyDisconnectedSpace G] [N.Normal]

/-- For an admissible class a closed normal subgroup is allowed
exactly when the associated canonical quotient map belongs to the class. -/
theorem allowsKernel_iff (hE : E.Admissible) (hn : IsClosed (N : Set G)) :
    E.AllowsKernel N ↔ E.Mem (ContinuousMonoidHom.quotientMk N) := by
  constructor
  · rintro ⟨Q, q, hq, he, hk⟩
    exact (hE.factor q hq he N hn hk).1
  · intro he
    have : TotallyDisconnectedSpace (G ⧸ N) := totallyDisconnectedSpace_quotient_closedNormal N hn
    exact ⟨ProfiniteGrp.of (G ⧸ N), ContinuousMonoidHom.quotientMk N,
      QuotientGroup.mk'_surjective N, he, (QuotientGroup.ker_mk' N).ge⟩

/-- A transition below an allowed kernel belongs to the admissible class. -/
theorem AllowsKernel.quotientStep_mem [M.Normal] (hE : E.Admissible) (h : E.AllowsKernel N)
    (hn : IsClosed (N : Set G)) (hm : IsClosed (M : Set G)) (hle : M ≤ N) :
    E.Mem (quotientStep hle) := by
  obtain ⟨Q, q, hq, he, hk⟩ := h
  exact hE.mem_quotientStep hq he hn hk hm hle

end EpimorphismClass

end ProCGroups.FreeProC.Characterization
