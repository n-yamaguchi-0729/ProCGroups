/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ProCGroups.Topologies.ContinuousMulEquiv
public import Mathlib.GroupTheory.QuotientGroup.Basic

/-! # Identifying continuous quotients with equal kernels -/

public section

universe u

open Function

namespace ProCGroups

variable {G : Type u} {Γ Δ : Type*} [Group G] [Group Γ] [Group Δ]
    [TopologicalSpace G] [TopologicalSpace Γ] [TopologicalSpace Δ]
    [CompactSpace G] [T2Space Γ] [T2Space Δ]

/-- Two continuous epimorphisms from the same compact group to
Hausdorff groups determine a unique isomorphism between their targets
when their kernels agree. -/
theorem existsUnique_continuousMulEquiv_of_ker_eq (p : G →* Γ) (q : G →* Δ)
    (hp : Surjective p) (hq : Surjective q) (hcp : Continuous p) (hcq : Continuous q)
    (h : p.ker = q.ker) : ∃! e : Γ ≃ₜ* Δ, ∀ x, e (p x) = q x := by
  let a := QuotientGroup.quotientKerEquivOfSurjective p hp
  let b := QuotientGroup.quotientKerEquivOfSurjective q hq
  let e := a.symm.trans ((QuotientGroup.quotientMulEquivOfEq h).trans b)
  have he (x : G) : e (p x) = q x := by
    change b (QuotientGroup.quotientMulEquivOfEq h
      (a.symm (a (QuotientGroup.mk x)))) = q x
    rw [a.symm_apply_apply, QuotientGroup.quotientMulEquivOfEq_mk]
    rfl
  have hc : Continuous e := by
    apply (hcp.isClosedMap.isQuotientMap hcp hp).continuous_iff.mpr
    rw [show e ∘ p = q from funext he]
    exact hcq
  have hi : Continuous e.symm := by
    apply (hcq.isClosedMap.isQuotientMap hcq hq).continuous_iff.mpr
    rw [show e.symm ∘ q = p from funext fun x ↦ (e.symm_apply_eq.mpr (he x).symm)]
    exact hcp
  refine ⟨⟨e, hc, hi⟩, he, ?_⟩
  intro f hf
  apply ContinuousMulEquiv.ext
  intro x
  obtain ⟨y, rfl⟩ := hp x
  exact (hf y).trans (he y).symm

end ProCGroups
