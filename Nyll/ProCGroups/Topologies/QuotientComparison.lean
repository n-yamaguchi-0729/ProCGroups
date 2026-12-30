/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Topology.Algebra.ContinuousMonoidHom
public import Mathlib.Topology.Algebra.Group.Quotient
public import Mathlib.GroupTheory.QuotientGroup.Basic

/-! # Comparing two quotient topologies without a separation assumption -/

@[expose] public section

noncomputable section

open Topology

namespace ProCGroups

variable {G A B : Type*} [Group G] [Group A] [Group B]
    [TopologicalSpace G] [TopologicalSpace A] [TopologicalSpace B]
    (p : G →* A) (q : G →* B)
    (hp : IsQuotientMap p) (hq : IsQuotientMap q) (he : p.ker = q.ker)

/-- Change of quotient presentation, allowing nonclosed kernels and
noncompact source groups. -/
def quotientComparison (hp : IsQuotientMap p) (hq : IsQuotientMap q) (he : p.ker = q.ker) :
    A ≃ₜ* B := by
  let a := QuotientGroup.quotientKerEquivOfSurjective p hp.surjective
  let b := QuotientGroup.quotientKerEquivOfSurjective q hq.surjective
  let e := a.symm.trans ((QuotientGroup.quotientMulEquivOfEq he).trans b)
  have h (x : G) : e (p x) = q x := by
    change b (QuotientGroup.quotientMulEquivOfEq he (a.symm (a (QuotientGroup.mk x)))) = q x
    rw [a.symm_apply_apply, QuotientGroup.quotientMulEquivOfEq_mk]
    rfl
  refine ⟨e, hp.continuous_iff.mpr ?_, hq.continuous_iff.mpr ?_⟩
  · exact hq.continuous.congr fun x => (h x).symm
  · exact hp.continuous.congr fun x => (e.symm_apply_eq.mpr (h x).symm).symm

@[simp]
theorem quotientComparison_apply (x : G) : quotientComparison p q hp hq he (p x) = q x := by
  let a := QuotientGroup.quotientKerEquivOfSurjective p hp.surjective
  let b := QuotientGroup.quotientKerEquivOfSurjective q hq.surjective
  change b (QuotientGroup.quotientMulEquivOfEq he (a.symm (a (QuotientGroup.mk x)))) = q x
  rw [a.symm_apply_apply, QuotientGroup.quotientMulEquivOfEq_mk]
  rfl

end ProCGroups
