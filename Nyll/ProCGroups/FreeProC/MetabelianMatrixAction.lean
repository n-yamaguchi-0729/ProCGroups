/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.LinearAlgebra.Matrix.Transvection
public import Nyll.ProCGroups.FiniteGeneration.CharacteristicChainsAndIndices
public import Nyll.ProCGroups.Topologies.ProfiniteContinuousAutomorphisms
public import Nyll.ProCGroups.FreeProC.ActualFreeProPAbelianCoordinates
public import Nyll.ProCGroups.FiniteStepSolvableQuotients.MetabelianAbelianEquivalence

/-! # Matrices on the original abelianization of a free metabelian pro-p group -/

@[expose] public section

noncomputable section

open ProCGroups.ProC ProCGroups.Abelian ProCGroups.FiniteStepSolvableQuotients
open ProCGroups.ContinuousAut ProCGroups.Generation ProCGroups.FiniteGeneration

namespace ProCGroups.FreeProC

universe u

variable {p : ℕ} [Fact p.Prime]
variable {P : Type u} [Group P] [TopologicalSpace P] [IsTopologicalGroup P]
  [CompactSpace P] [T2Space P] [TotallyDisconnectedSpace P]
variable {I : Type u} [Fintype I] [DecidableEq I] {μ : I → P}
variable (hμ : IsEpimorphicallyFreeProCGroupOnConvergingSet (C := FiniteGroupClass.pGroup p) I P μ)

local notation "A" => TopologicalAbelianization P
local notation "M" => MaxSolvQuot P 2
local notation "q" => metabelianAbelianProjection P
local notation "hA" => abelianization_hasPGroupOpenNormalBasis P p hμ.hasOpenNormalBasisInClass

local instance actualAbelianTDS : TotallyDisconnectedSpace A :=
  ProCGroups.totallyDisconnectedSpace_quotient_closedNormal
    (Subgroup.closedCommutator P) (Subgroup.isClosed_closedCommutator P)

variable (c : TopologicalAbelianization P ≃ₜ* (I → ULift.{u} (Multiplicative ℤ_[p])))

/-- The linear endomorphism of p-adic coordinates induced by a metabelian automorphism. -/
def metabelianAbelianLinearAction (f : ContinuousAut M) : (I → ℤ_[p]) →ₗ[ℤ_[p]] (I → ℤ_[p]) :=
  let _ : Module ℤ_[p] (Additive A) := abelianProPModule p hA
  let C := padicProductLinearEquiv p hA c
  let g := metabelianInducedAbelianEquiv (toContinuousMulEquiv f)
  C.toLinearMap.comp
    ((continuousHom_padicLinearMap p hA hA (ContinuousMonoidHom.ofClass g)).comp
      C.symm.toLinearMap)

omit [Fintype I] [DecidableEq I] in
/-- Its value at the abelian coordinates of a metabelian element is the
abelian coordinate vector of its image. -/
theorem metabelianAbelianLinearAction_apply_projection (f : ContinuousAut M) (x : M) :
    metabelianAbelianLinearAction hμ c f (fun i => (c (q x) i).down.toAdd) =
      (fun i => (c (q (f.val x)) i).down.toAdd) := by
  let _ : Module ℤ_[p] (Additive A) := abelianProPModule p hA
  let C := padicProductLinearEquiv p hA c
  let a := Additive.ofMul (q x)
  have hc : (fun i => (c (q x) i).down.toAdd) = C a := rfl
  rw [hc]
  change C (Additive.ofMul
    (metabelianInducedAbelianEquiv (toContinuousMulEquiv f) (C.symm (C a)).toMul)) = _
  rw [C.symm_apply_apply]
  change C (Additive.ofMul (metabelianInducedAbelianEquiv (toContinuousMulEquiv f) (q x))) =
    C (Additive.ofMul (q (f.val x)))
  apply congrArg (fun z : A => C (Additive.ofMul z))
  exact metabelianInducedAbelianEquiv_projection (toContinuousMulEquiv f) x

omit [CompactSpace P] [T2Space P] [TotallyDisconnectedSpace P]
  [Fintype I] [DecidableEq I] in
private theorem coordinateProjection_surjective :
    Function.Surjective (fun (x : M) (i : I) => (c (q x) i).down.toAdd) := by
  intro a
  obtain ⟨x, hx⟩ := metabelianAbelianProjection_surjective P
    (c.symm (fun i => ULift.up (Multiplicative.ofAdd (a i))))
  refine ⟨x, ?_⟩
  funext i
  change (c (q x) i).down.toAdd = a i
  rw [hx, c.apply_symm_apply]
  rfl

/-- Matrices of the action on the original abelian coordinates, as a homomorphism. -/
def metabelianAbelianMatrixAction : ContinuousAut M →* Matrix I I ℤ_[p] where
  toFun f := LinearMap.toMatrixAlgEquiv' (metabelianAbelianLinearAction hμ c f)
  map_one' := by
    rw [← map_one LinearMap.toMatrixAlgEquiv']
    apply congrArg (LinearMap.toMatrixAlgEquiv' (R := ℤ_[p]) (n := I))
    apply LinearMap.ext
    intro a
    obtain ⟨x, rfl⟩ := coordinateProjection_surjective c a
    rw [metabelianAbelianLinearAction_apply_projection]
    rfl
  map_mul' f g := by
    rw [← map_mul LinearMap.toMatrixAlgEquiv']
    apply congrArg (LinearMap.toMatrixAlgEquiv' (R := ℤ_[p]) (n := I))
    apply LinearMap.ext
    intro a
    obtain ⟨x, rfl⟩ := coordinateProjection_surjective c a
    rw [metabelianAbelianLinearAction_apply_projection]
    change _ = metabelianAbelianLinearAction hμ c f (metabelianAbelianLinearAction hμ c g _)
    rw [metabelianAbelianLinearAction_apply_projection,
      metabelianAbelianLinearAction_apply_projection]
    rfl

/-- Passing to the outer class preserves the matrix action, since inner
automorphisms act trivially on abelianization. -/
def outerMetabelianAbelianMatrixAction : Outer M →* Matrix I I ℤ_[p] :=
  QuotientGroup.lift (innerSubgroup M) (metabelianAbelianMatrixAction hμ c) (by
    intro f hf
    obtain ⟨b, hb⟩ : ∃ b : M, MulAut.conj b = f.val := hf
    change LinearMap.toMatrixAlgEquiv' _ = 1
    rw [← map_one LinearMap.toMatrixAlgEquiv']
    apply congrArg (LinearMap.toMatrixAlgEquiv' (R := ℤ_[p]) (n := I))
    apply LinearMap.ext
    intro a
    obtain ⟨x, rfl⟩ := coordinateProjection_surjective c a
    rw [metabelianAbelianLinearAction_apply_projection]
    simp only [← hb, MulAut.conj_apply, map_mul, map_inv, mul_inv_cancel_comm]
    rfl)

omit [Fintype I] in
include hμ in
/-- The Nielsen substitution which multiplies generator j on the left by
generator i is induced by a continuous automorphism of the original free group. -/
theorem exists_freeProP_nielsenTransvection [Finite I] (i j : I) (hij : i ≠ j) :
    ∃ e : P ≃ₜ* P, ∀ k : I, e (μ k) = if k = j then μ i * μ j else μ k := by
  let η (k : I) := if k = j then μ i * μ j else μ k
  have hηgen : TopologicallyGenerates (Set.range η) := by
    apply topologicallyGenerates_of_subset_closure hμ.generates_range
    rintro _ ⟨k, rfl⟩
    by_cases hk : k = j
    · subst k
      have hi : μ i ∈ Subgroup.closure (Set.range η) :=
        Subgroup.subset_closure ⟨i, ite_eq_right hij⟩
      have hj : μ i * μ j ∈ Subgroup.closure (Set.range η) :=
        Subgroup.subset_closure ⟨j, ite_eq_left rfl⟩
      have hmem := (Subgroup.closure (Set.range η)).mul_mem
        ((Subgroup.closure (Set.range η)).inv_mem hi) hj
      rwa [inv_mul_cancel_left] at hmem
    · exact Subgroup.subset_closure ⟨k, ite_eq_right hk⟩
  have hconv : FamilyConvergesToOneAlongOpenSubgroups η := fun _ => Set.toFinite _
  let f := hμ.liftHom hμ.hasOpenNormalBasisInClass η hconv hηgen
  have hOn (k : I) : f (μ k) = η k :=
    hμ.liftHom_apply hμ.hasOpenNormalBasisInClass η hconv hηgen k
  have hf : Function.Surjective f :=
    continuousMonoidHom_surjective_of_topologicallyGenerates_subset_range f hηgen (by
      rintro _ ⟨k, rfl⟩
      exact ⟨μ k, hOn k⟩)
  have hP : TopologicallyFinitelyGenerated P := by
    let s := (Set.finite_range μ).toFinset
    exact ⟨s, by rw [Set.Finite.coe_toFinset]; exact hμ.generates_range⟩
  obtain ⟨e, he⟩ := surjContinuousEndomorphismsAreAutomorphisms_of_topologicallyFinitelyGenerated
    hP f hf
  exact ⟨e, fun k => (he (μ k)).trans (hOn k)⟩

variable (hc : ∀ i : I, c (TopologicalAbelianization.mk P (μ i)) = padicBasisVector p i)

include hc in
/-- The projected Nielsen substitutions give the corresponding elementary
matrices on the original metabelian abelianization. -/
theorem exists_metabelianAbelianMatrixAction_eq_transvection (i j : I) (hij : i ≠ j) :
    ∃ a : ContinuousAut M, metabelianAbelianMatrixAction hμ c a =
      Matrix.transvection i j (1 : ℤ_[p]) := by
  obtain ⟨e, he⟩ := exists_freeProP_nielsenTransvection hμ i j hij
  let hchar : (topDerivedTop P 2).TopologicallyCharacteristic := inferInstance
  let a := ofContinuousMulEquiv (hchar.quotientContinuousMulEquiv e)
  refine ⟨a, ?_⟩
  apply Matrix.ext
  intro u v
  change LinearMap.toMatrixAlgEquiv' (metabelianAbelianLinearAction hμ c a) u v = _
  rw [LinearMap.toMatrixAlgEquiv'_apply]
  have hvec (k : I) : (fun w : I =>
      (c (TopologicalAbelianization.mk P (μ k)) w).down.toAdd) = Pi.single k 1 := by
    rw [hc k]
    funext w
    by_cases h : w = k
    · subst w
      rw [Pi.single_eq_same]
      simp only [padicBasisVector, Pi.mulSingle_eq_same]
      rfl
    · rw [Pi.single_eq_of_ne h]
      change ((@Pi.mulSingle I (fun _ => ULift.{u} (Multiplicative ℤ_[p])) _ (Classical.decEq I) k
        (ULift.up (Multiplicative.ofAdd (1 : ℤ_[p]))) w).down).toAdd = _
      exact congrArg (fun x : ULift.{u} (Multiplicative ℤ_[p]) => x.down.toAdd)
        (@Pi.mulSingle_eq_of_ne I (fun _ => ULift.{u} (Multiplicative ℤ_[p])) _
          (Classical.decEq I) k w h _)
  rw [← hvec v]
  change metabelianAbelianLinearAction hμ c a
      (fun w => (c (q (toMaxSolvQuot P 2 (μ v))) w).down.toAdd) u = _
  rw [metabelianAbelianLinearAction_apply_projection]
  change (c (q (toMaxSolvQuot P 2 (e (μ v)))) u).down.toAdd = _
  rw [metabelianAbelianProjection_apply_mk, he v]
  by_cases hv : v = j
  · subst v
    rw [ite_eq_left rfl, map_mul, map_mul]
    change (c (TopologicalAbelianization.mk P (μ i)) u).down.toAdd +
      (c (TopologicalAbelianization.mk P (μ j)) u).down.toAdd = _
    have hiu := congrFun (hvec i) u
    have hju := congrFun (hvec j) u
    change _ = @Pi.single I (fun _ => ℤ_[p]) _ _ i 1 u at hiu
    change _ = @Pi.single I (fun _ => ℤ_[p]) _ _ j 1 u at hju
    rw [hiu, hju]
    simp only [Matrix.transvection, Matrix.add_apply, Matrix.one_apply, Matrix.single_apply]
    rw [Pi.single_apply, Pi.single_apply]
    by_cases hui : u = i
    · subst u
      simp only [hij, and_true, ite_true, ite_false, zero_add, add_zero]
    · have hiu : i ≠ u := Ne.symm hui
      by_cases huj : u = j
      · subst u
        simp only [hij, Ne.symm hij, and_true, ite_true, ite_false, zero_add, add_zero]
      · simp only [hui, hiu, huj, and_true, ite_false]
  · have hvu := congrFun (hvec v) u
    change _ = @Pi.single I (fun _ => ℤ_[p]) _ _ v 1 u at hvu
    rw [ite_eq_right hv, hvu]
    rw [Pi.single_apply]
    simp only [Matrix.transvection, Matrix.add_apply, Matrix.one_apply, Matrix.single_apply]
    have hjv : j ≠ v := Ne.symm hv
    by_cases huv : u = v <;>
      simp only [huv, hjv, and_false, ite_true, ite_false, add_zero]

private theorem transvection_one_pow_eq (i j : I) (hij : i ≠ j) (n : ℕ) :
    Matrix.transvection i j (1 : ℤ_[p]) ^ n = Matrix.transvection i j (n : ℤ_[p]) := by
  induction n with
  | zero => rw [pow_zero, Nat.cast_zero, Matrix.transvection_zero]
  | succ n ih =>
    rw [pow_succ, ih, Matrix.transvection_mul_transvection_same i j hij, Nat.cast_succ]

include hc in
/-- An outer class centralizing an open subgroup acts by a scalar.
A positive power of each lifted Nielsen transvection already lies in the
open subgroup because it has finite order on the relevant finite quotients. -/
theorem outerMetabelianAbelianMatrixAction_scalar_of_centralizes_open
    (U : OpenSubgroup (Outer M)) (φ : Outer M) (hφ : ∀ a ∈ U, Commute a φ) :
    outerMetabelianAbelianMatrixAction hμ c φ ∈ Set.range (Matrix.scalar I) := by
  let f := outerMetabelianAbelianMatrixAction hμ c
  let m := QuotientGroup.mk' (innerSubgroup M)
  have hm : Continuous m := QuotientGroup.continuous_mk
  apply Matrix.mem_range_scalar_of_commute_single
  intro i j hij
  obtain ⟨a, ha⟩ := exists_metabelianAbelianMatrixAction_eq_transvection hμ c hc i j hij
  obtain ⟨n, hn, hU⟩ := exists_pow_mem_of_isOpen M (U.isOpen.preimage hm)
    (show m 1 ∈ U by rw [map_one]; exact U.one_mem) a
  change m (a ^ n) ∈ U at hU
  have h := ((hφ _ hU).map f).eq
  rw [map_pow m, map_pow f] at h
  have hfa : f (m a) = Matrix.transvection i j (1 : ℤ_[p]) := ha
  rw [hfa, transvection_one_pow_eq (p := p) i j hij] at h
  have hsingle : Matrix.single i j (n : ℤ_[p]) * f φ =
      f φ * Matrix.single i j (n : ℤ_[p]) := by
    simp only [Matrix.transvection, add_mul, mul_add, one_mul, mul_one] at h
    exact add_left_cancel h
  have hscale : (n : ℤ_[p]) • Matrix.single i j (1 : ℤ_[p]) =
      Matrix.single i j (n : ℤ_[p]) := by
    rw [Matrix.smul_single, smul_eq_mul, mul_one]
  rw [← hscale, smul_mul_assoc, mul_smul_comm] at hsingle
  exact smul_right_injective (Matrix I I ℤ_[p]) (Nat.cast_ne_zero.mpr hn.ne') hsingle


/-- A scalar matrix for this action means that every element of the original
abelianization is acted on by that same p-adic power. -/
theorem metabelianInducedAbelianEquiv_eq_padicPower_of_scalar
    (f : ContinuousAut M) (s : ℤ_[p])
    (hs : metabelianAbelianMatrixAction hμ c f = Matrix.scalar I s) (a : A) :
    metabelianInducedAbelianEquiv (toContinuousMulEquiv f) a =
      Completion.padicPowerHom p hA a (Multiplicative.ofAdd s) := by
  let _ : Module ℤ_[p] (Additive A) := abelianProPModule p hA
  let C := padicProductLinearEquiv p hA c
  let T := LinearMap.toMatrixAlgEquiv' (R := ℤ_[p]) (n := I)
  have hsT : T (s • LinearMap.id) = Matrix.scalar I s := by
    change T (s • 1) = _
    rw [map_smul, map_one, Matrix.smul_one_eq_diagonal, Matrix.scalar_apply]
  have hLin : metabelianAbelianLinearAction hμ c f = s • LinearMap.id := by
    apply T.injective
    exact hs.trans hsT.symm
  obtain ⟨x, rfl⟩ := metabelianAbelianProjection_surjective P a
  apply Additive.ofMul.injective
  apply C.injective
  have h := metabelianAbelianLinearAction_apply_projection hμ c f x
  rw [hLin] at h
  rw [metabelianInducedAbelianEquiv_projection]
  change C (Additive.ofMul (q (f.val x))) = C (s • Additive.ofMul (q x))
  have hC : C (s • Additive.ofMul (q x)) = s • C (Additive.ofMul (q x)) := map_smul C s _
  exact h.symm.trans hC.symm

end ProCGroups.FreeProC
