/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.FreeProC.IsomorphismLifting.SubdirectIsomorphism

/-!
# Isomorphisms over a common quotient of smaller weight
-/

@[expose] public section

namespace ProCGroups.FreeProC.Characterization

open LocalWeight ProC

universe u

open Order
open scoped Cardinal

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G]
    {H : Type u} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    [CompactSpace H] [T2Space H] [TotallyDisconnectedSpace H]
    [Infinite G] {E : EpimorphismClass.{u}}

namespace HasStrongLiftingProperty

variable (hE : E.Admissible) (hg : HasStrongLiftingProperty G E)
    (hh : HasStrongLiftingProperty H E) (hw : localWeight G = localWeight H)

include hE hg hh hw

variable {B : Type u} [Group B] [TopologicalSpace B] [T2Space B]

/-- Two epimorphisms with allowed kernels and common target of smaller
weight can be matched by an isomorphism. -/
theorem exists_equiv_over_of_allowed (φ : G →ₜ* B) (α : H →ₜ* B)
    (hφ : Function.Surjective φ) (hα : Function.Surjective α)
    (hl : E.AllowsKernel φ.toMonoidHom.ker) (hr : E.AllowsKernel α.toMonoidHom.ker)
    (hb : localWeight B < localWeight G) :
    ∃ e : G ≃ₜ* H, ∀ g, α (e g) = φ g := by
  have hR := isClosedSubdirect_pullback φ α hφ hα
  obtain ⟨e, he⟩ := hR.exists_equiv_of_strong_lifting hE hg hh hw
    (by rwa [goursatFst_pullback]) (by rwa [goursatSnd_pullback])
    (by rwa [goursatSnd_pullback, quotientLocalWeight_of_surjective α hα rfl])
  exact ⟨e, fun g ↦ (show φ g = α (e g) from he g).symm⟩

/-- Two members of the class over the same sufficiently small base
are isomorphic as epimorphisms. -/
theorem exists_equiv_over [IsTopologicalGroup B] [CompactSpace B] [TotallyDisconnectedSpace B]
    (φ : G →ₜ* B) (α : H →ₜ* B) (hφ : Function.Surjective φ) (hα : Function.Surjective α)
    (hl : E.Mem φ) (hr : E.Mem α) (hb : localWeight B < localWeight G) :
    ∃ e : G ≃ₜ* H, ∀ g, α (e g) = φ g :=
  exists_equiv_over_of_allowed hE hg hh hw φ α hφ hα
    (EpimorphismClass.allowsKernel_ker hφ hl) (EpimorphismClass.allowsKernel_ker hα hr) hb

end HasStrongLiftingProperty

end ProCGroups.FreeProC.Characterization
