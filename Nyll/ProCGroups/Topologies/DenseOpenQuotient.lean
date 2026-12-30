/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Topology.Algebra.ContinuousMonoidHom
public import Mathlib.Topology.Algebra.Group.Quotient
public import Mathlib.Topology.Algebra.OpenSubgroup
public import Mathlib.GroupTheory.QuotientGroup.Basic

/-! # Computing a discrete quotient on a dense image -/

@[expose] public section

noncomputable section

namespace ProCGroups

variable {A B : Type*} [Group A] [Group B] [TopologicalSpace A] [TopologicalSpace B]
    [IsTopologicalGroup A] [IsTopologicalGroup B]
    (f : A →* B) (hc : Continuous f) (hd : DenseRange f)
    (H : Subgroup A) [H.Normal] (U : OpenSubgroup B) [U.toSubgroup.Normal]
    (he : U.toSubgroup.comap f = H)

/-- A dense homomorphism induces an equivalence on discrete quotients
by corresponding open normal subgroups, even at infinite index. -/
@[to_additive denseOpenQuotientAddEquiv
  /-- A dense homomorphism induces an equivalence on discrete quotients
  by corresponding open normal subgroups, even at infinite index. -/]
def denseOpenQuotientEquiv (hc : Continuous f) (hd : DenseRange f)
    (H : Subgroup A) [H.Normal] (U : OpenSubgroup B) [U.toSubgroup.Normal]
    (he : U.toSubgroup.comap f = H) : (A ⧸ H) ≃ₜ* (B ⧸ U.toSubgroup) := by
  have ho : IsOpen (H : Set A) := by
    rw [← he]
    exact U.isOpen.preimage hc
  have := QuotientGroup.discreteTopology ho
  have := QuotientGroup.discreteTopology U.isOpen
  let q := QuotientGroup.mk' U.toSubgroup
  have hq : Continuous q := QuotientGroup.continuous_mk
  have hk : H = (q.comp f).ker := by
    rw [← he]
    exact SetLike.ext fun a => (QuotientGroup.eq_one_iff (N := U.toSubgroup) (f a)).symm
  have hs : DenseRange (q.comp f) := (QuotientGroup.mk'_surjective _).denseRange.comp hd hq
  rw [DenseRange, dense_discrete, Set.range_eq_univ] at hs
  exact { QuotientGroup.liftEquiv H (φ := q.comp f) hs hk with
    continuous_toFun := continuous_of_discreteTopology
    continuous_invFun := continuous_of_discreteTopology }

@[to_additive (attr := simp) denseOpenQuotientAddEquiv_mk]
theorem denseOpenQuotientEquiv_mk (x : A) :
    denseOpenQuotientEquiv f hc hd H U he (QuotientGroup.mk' H x) =
      QuotientGroup.mk' U.toSubgroup (f x) :=
  rfl

end ProCGroups
