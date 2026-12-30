/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Topology.Algebra.Group.Quotient
public import Mathlib.Topology.Algebra.Group.Subgroup
public import Mathlib.Topology.Algebra.ContinuousMonoidHom
public import Mathlib.GroupTheory.QuotientGroup.Basic

/-! # Component quotients of reciprocity maps that kill a subgroup -/

@[expose] public section

noncomputable section

open Topology

namespace ProCGroups.Abelian

variable {G H : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [Group H] [TopologicalSpace H]
    (K : Subgroup G) [K.Normal] (ρ : G →ₜ* H)

local notation "D" => Subgroup.connectedComponentOfOne G
local notation "Dq" => Subgroup.connectedComponentOfOne (G ⧸ K)

/-- The quotient map used before removing the connected component. -/
def reciprocityLift (h : K ≤ ρ.toMonoidHom.ker) : (G ⧸ K) →ₜ* H where
  toMonoidHom := QuotientGroup.lift K ρ.toMonoidHom h
  continuous_toFun := (QuotientGroup.isQuotientMap_mk K).continuous_iff.mpr ρ.continuous

omit [IsTopologicalGroup G] in
@[simp]
theorem reciprocityLift_mk (h : K ≤ ρ.toMonoidHom.ker) (a : G) :
    reciprocityLift K ρ h (QuotientGroup.mk a) = ρ a := rfl

/-- The newly created quotient has no extra connected kernel when
reciprocity is exact up to the original component and the given subgroup. -/
theorem reciprocityLift_ker [TotallyDisconnectedSpace H] (h : K ≤ ρ.toMonoidHom.ker)
    (hk : ρ.toMonoidHom.ker = K ⊔ D) :
    (reciprocityLift K ρ h).toMonoidHom.ker = Dq := by
  apply le_antisymm
  · intro x hx
    obtain ⟨a, rfl⟩ := QuotientGroup.mk'_surjective K x
    change a ∈ ρ.toMonoidHom.ker at hx
    rw [hk, Subgroup.mem_sup_of_normal_left] at hx
    obtain ⟨b, hb, d, hd, rfl⟩ := hx
    have he : QuotientGroup.mk' K b = 1 := (QuotientGroup.eq_one_iff b).mpr hb
    rw [map_mul, he, one_mul]
    have hc : Continuous (QuotientGroup.mk' K) := QuotientGroup.continuous_mk
    have hd' := hc.mapsTo_connectedComponent 1 hd
    rw [map_one] at hd'
    exact hd'
  · intro x hx
    have hc : Continuous (reciprocityLift K ρ h) := (reciprocityLift K ρ h).continuous
    have he := hc.mapsTo_connectedComponent 1 hx
    rw [connectedComponent_eq_singleton, map_one] at he
    exact he

variable [(Subgroup.connectedComponentOfOne (G ⧸ K)).Normal]

/-- Topological first isomorphism theorem on the component quotient
of the intermediate group. Both inverse laws hold before completion. -/
def componentEquivOfLift [TotallyDisconnectedSpace H] (h : K ≤ ρ.toMonoidHom.ker)
    (hk : ρ.toMonoidHom.ker = K ⊔ D) (hq : IsQuotientMap ρ) :
    ((G ⧸ K) ⧸ Dq) ≃ₜ* H := by
  let f := reciprocityLift K ρ h
  have hs : Function.Surjective f := by
    intro y
    obtain ⟨a, rfl⟩ := hq.surjective y
    exact ⟨QuotientGroup.mk a, rfl⟩
  let e := (QuotientGroup.quotientMulEquivOfEq (reciprocityLift_ker K ρ h hk).symm).trans
    (QuotientGroup.quotientKerEquivOfSurjective f.toMonoidHom hs)
  have he (a : G) : e (QuotientGroup.mk (QuotientGroup.mk a)) = ρ a := rfl
  refine { toMulEquiv := e, continuous_toFun := ?_, continuous_invFun := ?_ }
  · exact (QuotientGroup.isQuotientMap_mk Dq).continuous_iff.mpr f.continuous
  · apply hq.continuous_iff.mpr
    have hc : Continuous (fun a : G => QuotientGroup.mk' Dq (QuotientGroup.mk' K a)) :=
      QuotientGroup.continuous_mk.comp QuotientGroup.continuous_mk
    exact hc.congr fun a => by
      change _ = e.symm (ρ a)
      rw [← he, e.symm_apply_apply]
      rfl

@[simp]
theorem componentEquivOfLift_mk [TotallyDisconnectedSpace H]
    (h : K ≤ ρ.toMonoidHom.ker) (hk : ρ.toMonoidHom.ker = K ⊔ D)
    (hq : IsQuotientMap ρ) (a : G) :
    componentEquivOfLift K ρ h hk hq (QuotientGroup.mk (QuotientGroup.mk a)) = ρ a := rfl

end ProCGroups.Abelian
