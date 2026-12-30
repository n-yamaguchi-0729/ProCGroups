/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.FreeProC.ProfiniteAbelianCoordinates

/-! # Cyclic coordinate kernels in a product of two profinite integers -/

@[expose] public section

noncomputable section

open ProCGroups.Completion

namespace ProCGroups.FreeProC

universe u

variable {I G : Type u} [CommGroup G] [TopologicalSpace G]

/-- Projection onto one specified profinite integer coordinate. -/
def profiniteIntegerCoordinate
    (e : G ≃ₜ* (I → ULift.{u} (Multiplicative ProfiniteInteger))) (i : I) :
    G →ₜ* Multiplicative ProfiniteInteger where
  toFun a := (e a i).down
  map_one' := by rw [map_one]; rfl
  map_mul' a b := by rw [map_mul]; rfl
  continuous_toFun := continuous_uliftDown.comp ((continuous_apply i).comp e.continuous)

theorem profiniteIntegerCoordinate_surjective
    (e : G ≃ₜ* (I → ULift.{u} (Multiplicative ProfiniteInteger))) (i : I) :
    Function.Surjective (profiniteIntegerCoordinate e i) := by
  intro z
  obtain ⟨x, hx⟩ := e.surjective (fun _ => ULift.up z)
  exact ⟨x, congrArg (fun y => (y i).down) hx⟩

theorem profiniteIntegerCoordinate_apply_basis
    (e : G ≃ₜ* (I → ULift.{u} (Multiplicative ProfiniteInteger))) {a : G} {i : I}
    (ha : e a = profiniteBasisVector i) :
    profiniteIntegerCoordinate e i a = Multiplicative.ofAdd (1 : ProfiniteInteger) := by
  classical
  change (e a i).down = _
  rw [ha, profiniteBasisVector, Pi.mulSingle_eq_same]

variable [IsTopologicalGroup G]

/-- In a two-coordinate profinite integer group, the kernel of the second
coordinate is the closed cyclic subgroup of the first basis element. -/
theorem ker_profiniteIntegerCoordinate_eq_closure_zpowers
    (e : G ≃ₜ* (I → ULift.{u} (Multiplicative ProfiniteInteger)))
    {a : G} {i j : I} (hij : i ≠ j) (hijall : ∀ k : I, k = i ∨ k = j)
    (ha : e a = profiniteBasisVector i) :
    (profiniteIntegerCoordinate e j).toMonoidHom.ker = (Subgroup.zpowers a).topologicalClosure := by
  classical
  let χ := profiniteIntegerCoordinate e j
  let N := (Subgroup.zpowers a).topologicalClosure
  have hχ : χ a = 1 := by
    change (e a j).down = _
    rw [ha, profiniteBasisVector, Pi.mulSingle_eq_of_ne hij.symm]
    rfl
  have hc : IsClosed (χ.toMonoidHom.ker : Set G) := ContinuousMonoidHom.isClosed_ker χ
  refine le_antisymm ?_ (Subgroup.topologicalClosure_minimal _ (Subgroup.zpowers_le.mpr hχ) hc)
  intro x hx
  have hxj : e x j = 1 := ULift.ext hx
  have hxline : e x = Pi.mulSingle i (e x i) := by
    funext k
    rcases hijall k with rfl | rfl
    · rw [Pi.mulSingle_eq_same]
    · rw [Pi.mulSingle_eq_of_ne hij.symm, hxj]
  let g (r : ProfiniteInteger) : G :=
    e.symm (Pi.mulSingle i (ULift.up (Multiplicative.ofAdd r)))
  have hgc : Continuous g :=
    e.symm.continuous.comp ((continuous_mulSingle i).comp
      (continuous_uliftUp.comp continuous_ofAdd))
  have hg (r : ProfiniteInteger) : g r ∈ N := by
    refine denseRange_intToProCInteger_allFinite.induction_on (p := fun v => g v ∈ N) r
      ((Subgroup.zpowers a).isClosed_topologicalClosure.preimage hgc) ?_
    intro n
    change g (n : ProfiniteInteger) ∈ N
    have hn : (ULift.up (Multiplicative.ofAdd (n : ProfiniteInteger)) :
        ULift.{u} (Multiplicative ProfiniteInteger)) =
          (ULift.up (Multiplicative.ofAdd (1 : ProfiniteInteger))) ^ n := by
      apply ULift.ext
      apply Multiplicative.ext
      change (n : ProfiniteInteger) = n • (1 : ProfiniteInteger)
      rw [zsmul_eq_mul, mul_one]
    change e.symm (Pi.mulSingle i (ULift.up (Multiplicative.ofAdd (n : ProfiniteInteger)))) ∈ N
    rw [hn, Pi.mulSingle_zpow, map_zpow]
    change e.symm (profiniteBasisVector i) ^ n ∈ N
    rw [← ha, e.symm_apply_apply]
    exact (Subgroup.zpowers a).le_topologicalClosure (Subgroup.zpow_mem_zpowers a n)
  have hxg : g (e x i).down.toAdd = x := by
    change e.symm (Pi.mulSingle i (e x i)) = x
    rw [← hxline, e.symm_apply_apply]
  exact hxg ▸ hg (e x i).down.toAdd

end ProCGroups.FreeProC
