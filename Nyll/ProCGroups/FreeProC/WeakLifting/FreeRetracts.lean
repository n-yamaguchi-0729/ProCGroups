/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.FreeProC.Converging.NontrivialBasis
public import Nyll.ProCGroups.FreeProC.WeakLifting.PointedFree

/-!
# Weak lifting by convergent bases and retracts
-/

@[expose] public section

namespace ProCGroups.FreeProC

open Characterization ProC

universe u

variable {C : FiniteGroupClass.{u}} {X : Type u}
    {F : Type u} [Group F] [TopologicalSpace F] [IsTopologicalGroup F]
    [CompactSpace F] [T2Space F] [TotallyDisconnectedSpace F] {ι : X → F}
    (hι : IsEpimorphicallyFreeProCGroupOnConvergingSet (C := C) X F ι)

namespace IsEpimorphicallyFreeProCGroupOnConvergingSet

include hι in
/-- A free group on a converging basis for a variety lifts arbitrary
maps through pro-`C` epimorphisms. -/
theorem exists_lift_along_epimorphism
    (hC : C.Variety)
    {A : Type u} [Group A] [TopologicalSpace A] [IsTopologicalGroup A]
    [CompactSpace A] [T2Space A] [TotallyDisconnectedSpace A]
    {B : Type u} [Group B] [TopologicalSpace B] [T2Space B]
    (ha : HasOpenNormalBasisInClass C A) (α : A →ₜ* B) (hα : Function.Surjective α)
    (φ : F →ₜ* B) : ∃ ψ : F →ₜ* A, α.comp ψ = φ := by
  let : TopologicalSpace X := ⊥
  have : DiscreteTopology X := ⟨rfl⟩
  exact hι.onePoint.exists_lift_along_epimorphism hC ha α hα φ

include hι in
/-- Every embedding problem of pro-`C` groups for a free pro-`C`
group has a weak solution when `C` is a variety. -/
theorem hasWeakLiftingProperty (hC : C.Variety) :
    HasWeakLiftingProperty F (.proC C) := by
  intro A _ _ _ _ _ _ B _ _ _ _ _ _ α hα he φ _
  exact hι.exists_lift_along_epimorphism hC he.1 α hα φ

end IsEpimorphicallyFreeProCGroupOnConvergingSet

namespace Characterization

omit [IsTopologicalGroup F] [CompactSpace F] [T2Space F] [TotallyDisconnectedSpace F] in
/-- Weak lifting passes to any continuous retract. -/
theorem HasWeakLiftingProperty.retract {E : EpimorphismClass.{u}}
    (h : HasWeakLiftingProperty F E) {G : Type u} [Group G] [TopologicalSpace G]
    (i : G →ₜ* F) (p : F →ₜ* G) (hs : Function.LeftInverse p i) :
    HasWeakLiftingProperty G E := by
  intro A _ _ _ _ _ _ B _ _ _ _ _ _ α hα he φ hφ
  obtain ⟨ψ, hp⟩ := h α hα he (φ.comp p) (hφ.comp hs.surjective)
  refine ⟨ψ.comp i, ContinuousMonoidHom.ext fun g ↦ ?_⟩
  exact (DFunLike.congr_fun hp (i g)).trans (congrArg φ (hs g))

end Characterization

end ProCGroups.FreeProC
