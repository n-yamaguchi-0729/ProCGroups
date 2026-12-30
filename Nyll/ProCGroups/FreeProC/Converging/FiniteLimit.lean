/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.FreeProC.Converging.FiniteProjections
public import Nyll.ProCGroups.InverseSystems.CofinalGroups

/-!
# A free pro-`C` group as a limit of finite-rank free groups

The comparison map is surjective by compactness and injective by
the finite-projection kernel criterion. No hereditary hypothesis on
the formation is needed.
-/

@[expose] public section

noncomputable section

namespace ProCGroups.FreeProC.IsEpimorphicallyFreeProCGroupOnConvergingSet

open FiniteGroupClass Generation ProC

universe u

variable {C : FiniteGroupClass.{u}} {X : Type u}
    {F : Type u} [Group F] [TopologicalSpace F] [IsTopologicalGroup F]
    [CompactSpace F] [T2Space F] [TotallyDisconnectedSpace F]
    {ι : X → F} (hι : IsEpimorphicallyFreeProCGroupOnConvergingSet (C := C) X F ι)

open InverseSystems

variable (hC : C.Formation)

/-- The comparison from a free group to its finite-rank inverse system. -/
def toFiniteLimit : F →ₜ* (finiteBasisSystem hC X).inverseLimit where
  toFun := (finiteBasisSystem hC X).inverseLimitLift _ (hι.finiteProjection_compatible hC)
  map_one' := (finiteBasisSystem hC X).ext fun s ↦ map_one (hι.finiteProjection hC s)
  map_mul' x y := (finiteBasisSystem hC X).ext fun s ↦ map_mul (hι.finiteProjection hC s) x y
  continuous_toFun := (finiteBasisSystem hC X).continuous_inverseLimitLift _
    (fun s ↦ (hι.finiteProjection hC s).continuous) (hι.finiteProjection_compatible hC)

/-- All the finite-rank projections together give a bijection. -/
theorem toFiniteLimit_bijective : Function.Bijective (hι.toFiniteLimit hC) := by
  classical
  constructor
  · apply (injective_iff_map_eq_one (hι.toFiniteLimit hC)).mpr
    intro x hx
    exact hι.eq_one_of_finiteProjections hC fun s ↦
      congrArg ((finiteBasisSystem hC X).projection s) hx
  · exact (finiteBasisSystem hC X).surjective_inverseLimitLift _
      (fun s ↦ (hι.finiteProjection hC s).continuous) (hι.finiteProjection_compatible hC)
      (hι.finiteProjection_surjective hC) (fun s t ↦ ⟨s ⊔ t, le_sup_left, le_sup_right⟩)

/-- **Ribes–Zalesskii, Corollary 3.3.10(b).** The free group on a
set converging to one is the inverse limit over finite alphabets. -/
def finiteLimitEquiv : F ≃ₜ* (finiteBasisSystem hC X).inverseLimit :=
  ContinuousMulEquiv.ofBijectiveCompactToT2 (hι.toFiniteLimit hC).toMonoidHom
    (hι.toFiniteLimit hC).continuous (hι.toFiniteLimit_bijective hC)

/-- The comparison with the inverse limit uses the canonical projections. -/
@[simp]
theorem projection_finiteLimitEquiv (s : Finset X) (x : F) :
    (finiteBasisSystem hC X).projection s (hι.finiteLimitEquiv hC x) =
      hι.finiteProjection hC s x :=
  rfl

end ProCGroups.FreeProC.IsEpimorphicallyFreeProCGroupOnConvergingSet
