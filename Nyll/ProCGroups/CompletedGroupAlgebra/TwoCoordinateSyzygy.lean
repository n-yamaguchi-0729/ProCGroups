/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.CompletedGroupAlgebra.ProfiniteCyclicDifference
public import Nyll.ProCGroups.CompletedGroupAlgebra.CyclicQuotientIdeal
public import Nyll.ProCGroups.FreeProC.CyclicAbelianCoordinates

/-! # Two-coordinate syzygies in a full completed group algebra -/

@[expose] public section

noncomputable section

open ProCGroups ProCGroups.ProC ProCGroups.Completion ProCGroups.FreeProC

namespace FoxDifferential

universe u

local notation "C" => FiniteGroupClass.allFinite

/-- The two standard group-like differences of a rank-two profinite
integer group have exactly their usual syzygies. -/
theorem exists_zcGroupLike_profiniteIntegerCoordinates_syzygy
    {I G : Type u} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
    (e : G ≃ₜ* (I → ULift.{u} (Multiplicative ProfiniteInteger)))
    {a b : G} {i j : I} (hij : i ≠ j) (hijall : ∀ k : I, k = i ∨ k = j)
    (ha : e a = profiniteBasisVector i) (hb : e b = profiniteBasisVector j)
    (r s : ZCCompletedGroupAlgebra C G)
    (h : (zcGroupLike C G a - 1) * r = (zcGroupLike C G b - 1) * s) :
    ∃ t, r = (zcGroupLike C G b - 1) * t ∧ s = (zcGroupLike C G a - 1) * t := by
  classical
  let K := ULift.{u} (Multiplicative ProfiniteInteger)
  let p : G →ₜ* K :=
    { toFun := fun g => e g j
      map_one' := by rw [map_one]; rfl
      map_mul' a b := by rw [map_mul]; rfl
      continuous_toFun := (continuous_apply j).comp e.continuous }
  let down : K →ₜ* Multiplicative ProfiniteInteger :=
    { toMonoidHom := (MulEquiv.ulift : K ≃* Multiplicative ProfiniteInteger).toMonoidHom
      continuous_toFun := continuous_uliftDown }
  have hp : Function.Surjective p := by
    intro z
    obtain ⟨x, hx⟩ := e.surjective (fun _ : I => z)
    exact ⟨x, congrFun hx j⟩
  have hker : p.toMonoidHom.ker = (Subgroup.zpowers a).topologicalClosure := by
    rw [← ker_profiniteIntegerCoordinate_eq_closure_zpowers e hij hijall ha]
    ext z
    change (e z j = 1) ↔ ((e z j).down = 1)
    exact ⟨fun hz => congrArg ULift.down hz, ULift.ext⟩
  have hpA : p a = 1 := by
    change e a j = 1
    rw [ha, profiniteBasisVector, Pi.mulSingle_eq_of_ne hij.symm]
  have hpB : down (p b) = Multiplicative.ofAdd (1 : ProfiniteInteger) :=
    profiniteIntegerCoordinate_apply_basis e hb
  let f := zcCompletedGroupAlgebraMap C FiniteGroupClass.allFinite_hereditary p
  have h₀ : ((zcGroupLike C K (p b)) - 1) * f s = 0 := by
    have hm := congrArg f h
    rw [map_mul, map_mul, map_sub, map_sub, map_one,
      zcCompletedGroupAlgebraMap_groupLike, zcCompletedGroupAlgebraMap_groupLike,
      hpA, map_one, sub_self, zero_mul] at hm
    exact hm.symm
  have hs : f s = 0 :=
    zcGroupLike_sub_one_mul_eq_zero_of_profiniteIntegerCharacter (p b) down hpB _ h₀
  have hS : s ∈ Ideal.span {zcGroupLike C G a - 1} := by
    rw [← zcCompletedGroupAlgebraMap_ker_eq_span_cyclic C
      FiniteGroupClass.allFinite_hereditary FiniteGroupClass.allFinite_formation p hp
      (ContinuousMonoidHom.isOpenMap_of_surjective_compact_t2 p hp) a hker]
    exact hs
  obtain ⟨t, ht⟩ := Ideal.mem_span_singleton.mp hS
  refine ⟨t, ?_, ht⟩
  have ht' : (zcGroupLike C G a - 1) * (r - (zcGroupLike C G b - 1) * t) = 0 := by
    rw [mul_sub, h, ht]
    ring
  exact sub_eq_zero.mp (zcGroupLike_sub_one_mul_eq_zero_of_profiniteIntegerCharacter a
    (profiniteIntegerCoordinate e i) (profiniteIntegerCoordinate_apply_basis e ha) _ ht')

end FoxDifferential
