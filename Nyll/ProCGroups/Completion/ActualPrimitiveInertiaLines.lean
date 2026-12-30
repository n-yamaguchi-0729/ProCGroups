/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/
module

public import Nyll.ProCGroups.FreeProC.ActualFreeProPAbelianCoordinates
public import Nyll.ProCGroups.Completion.PadicPowerRange

/-! # Nontrivial intersection identifies actual primitive abelian inertia lines

Both primitive elements come from actual marked free bases; their coordinate
retractions and the target's torsion-freeness are derived. The first element
may be transported through any continuous equivalence of the original
abelianizations, as occurs in the peripheral recognition argument.
-/

@[expose] public section
noncomputable section

namespace ProCGroups.Completion

open ProCGroups.ProC

/-- A unit p-adic power generates the same original closed cyclic subgroup. -/
theorem closure_zpowers_padicPower_unit
    (p : ℕ) [Fact p.Prime]
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G]
    (hG : HasOpenNormalBasisInClass (FiniteGroupClass.pGroup p) G)
    (x : G) (u : ℤ_[p]ˣ) :
    (Subgroup.zpowers (padicPowerHom p hG x
      (Multiplicative.ofAdd (u : ℤ_[p])))).topologicalClosure =
        (Subgroup.zpowers x).topologicalClosure := by
  let y := padicPowerHom p hG x (Multiplicative.ofAdd (u : ℤ_[p]))
  have hy : y ∈ (Subgroup.zpowers x).topologicalClosure := by
    rw [← padicPowerHom_range_eq_closure_zpowers p hG x]
    exact ⟨Multiplicative.ofAdd (u : ℤ_[p]), rfl⟩
  have hback : padicPowerHom p hG y (Multiplicative.ofAdd (↑u⁻¹ : ℤ_[p])) = x := by
    change padicPowerHom p hG
      (padicPowerHom p hG x (Multiplicative.ofAdd (u : ℤ_[p])))
      (Multiplicative.ofAdd (↑u⁻¹ : ℤ_[p])) = x
    rw [padicPowerHom_mul, Units.mul_inv, padicPowerHom_one]
  have hx : x ∈ (Subgroup.zpowers y).topologicalClosure := by
    rw [← padicPowerHom_range_eq_closure_zpowers p hG y]
    exact ⟨Multiplicative.ofAdd (↑u⁻¹ : ℤ_[p]), hback⟩
  exact le_antisymm
    ((Subgroup.zpowers y).topologicalClosure_minimal
      (Subgroup.zpowers_le.mpr hy) (Subgroup.zpowers x).isClosed_topologicalClosure)
    ((Subgroup.zpowers x).topologicalClosure_minimal
      (Subgroup.zpowers_le.mpr hx) (Subgroup.zpowers y).isClosed_topologicalClosure)

end ProCGroups.Completion

namespace ProCGroups.FreeProC

open ProCGroups.ProC ProCGroups.Abelian ProCGroups.FiniteStepSolvableQuotients
open ProCGroups.Completion AnabelianGeometry.CuspidalInertia

universe u
variable {p : ℕ} [Fact p.Prime]
variable {P Q : Type u} [Group P] [TopologicalSpace P] [IsTopologicalGroup P]
variable [CompactSpace P] [T2Space P] [TotallyDisconnectedSpace P]
variable [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q]
variable [CompactSpace Q] [T2Space Q] [TotallyDisconnectedSpace Q]
variable {I J : Type u} [Finite I] [Finite J] {μ : I → P} {ν : J → Q}
variable (hμ : IsEpimorphicallyFreeProCGroupOnConvergingSet
  (C := FiniteGroupClass.pGroup p) I P μ)
variable (hν : IsEpimorphicallyFreeProCGroupOnConvergingSet
  (C := FiniteGroupClass.pGroup p) J Q ν)

local notation "A" => TopologicalAbelianization P
local notation "B" => TopologicalAbelianization Q
local notation "hA" => abelianization_hasPGroupOpenNormalBasis P p hμ.hasOpenNormalBasisInClass
local notation "hB" => abelianization_hasPGroupOpenNormalBasis Q p hν.hasOpenNormalBasisInClass

local instance primitiveLineAbelianTDS
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G] :
    TotallyDisconnectedSpace (TopologicalAbelianization G) :=
  ProCGroups.totallyDisconnectedSpace_quotient_closedNormal
    (Subgroup.closedCommutator G) (Subgroup.isClosed_closedCommutator G)

include hμ hν in
/-- Two actual marked primitive abelian lines, one transported by an original
equivalence, coincide as soon as their closed cyclic subgroups meet nontrivially. -/
theorem actualFreeProPAbelian_primitive_lines_eq_of_intersection
    (α : A ≃ₜ* B) (i : I) (j : J) (z : B)
    (hzx : z ∈ (Subgroup.zpowers (α (TopologicalAbelianization.mk P (μ i)))).topologicalClosure)
    (hzy : z ∈ (Subgroup.zpowers (TopologicalAbelianization.mk Q (ν j))).topologicalClosure)
    (hz : z ≠ 1) :
    (Subgroup.zpowers (α (TopologicalAbelianization.mk P (μ i)))).topologicalClosure =
      (Subgroup.zpowers (TopologicalAbelianization.mk Q (ν j))).topologicalClosure := by
  let : Module ℤ_[p] (Additive A) := abelianProPModule p hA
  let : Module ℤ_[p] (Additive B) := abelianProPModule p hB
  let : NoZeroSMulDivisors ℤ_[p] (Additive B) := actualFreeProPAbelian_noZeroSMulDivisors hν
  let x : Additive B := Additive.ofMul (α (TopologicalAbelianization.mk P (μ i)))
  let y : Additive B := Additive.ofMul (TopologicalAbelianization.mk Q (ν j))
  let fx : Additive B →ₗ[ℤ_[p]] ℤ_[p] := (actualFreeProPAbelianCoordinate hμ i).comp
    (continuousHom_padicLinearMap p hB hA (ContinuousMonoidHom.ofClass α.symm))
  let fy := actualFreeProPAbelianCoordinate hν j
  have hx : fx x = 1 := by
    change actualFreeProPAbelianCoordinate hμ i (Additive.ofMul
      (α.symm (α (TopologicalAbelianization.mk P (μ i))))) = 1
    rw [α.symm_apply_apply]
    exact actualFreeProPAbelianCoordinate_basis hμ i
  have hy : fy y = 1 := actualFreeProPAbelianCoordinate_basis hν j
  have hzx' : z ∈ (padicPowerHom p hB x.toMul).toMonoidHom.range :=
    (padicPowerHom_range_eq_closure_zpowers p hB x.toMul).ge hzx
  have hzy' : z ∈ (padicPowerHom p hB y.toMul).toMonoidHom.range :=
    (padicPowerHom_range_eq_closure_zpowers p hB y.toMul).ge hzy
  obtain ⟨a, ha⟩ := hzx'
  obtain ⟨b, hb⟩ := hzy'
  have hab : a.toAdd • x = b.toAdd • y := ha.trans hb.symm
  have hne : a.toAdd • x ≠ 0 := fun h => hz (ha.symm.trans h)
  obtain ⟨u, hu⟩ := exists_unit_smul_of_nonzero_intersection_of_retractions
    x y fx fy hx hy a.toAdd b.toAdd hab hne
  have hpower : y.toMul = padicPowerHom p hB x.toMul (Multiplicative.ofAdd (u : ℤ_[p])) := hu
  exact ((congrArg (fun g : B => (Subgroup.zpowers g).topologicalClosure) hpower).trans
    (closure_zpowers_padicPower_unit p hB x.toMul u)).symm

end ProCGroups.FreeProC
