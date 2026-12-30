/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.GroupTheory.Torsion
public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.Algebra.Group.Subgroup.Defs
import Mathlib.Algebra.Group.Subgroup.Finite
public import Mathlib.Algebra.Group.Subgroup.Lattice
public import Mathlib.Algebra.Group.Subgroup.Ker
public import Mathlib.Algebra.Module.LinearMap.Defs
public import Mathlib.Algebra.Module.LinearMap.End
public import Mathlib.Algebra.Module.Torsion.Basic
public import Mathlib.Algebra.Algebra.Defs
public import Mathlib.Algebra.Algebra.Basic
import Mathlib.Algebra.Field.Rat
import Mathlib.Algebra.Ring.Rat
public import Mathlib.Data.Nat.Factorization.Defs
public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.Data.Int.Basic
public import Mathlib.Data.Int.Cast.Lemmas
public import Mathlib.Data.ZMod.Basic
public import Mathlib.SetTheory.Cardinal.Finite
public import Mathlib.Data.Set.Finite.Basic
public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Algebra.Polynomial.Degree.Defs
public import Mathlib.Algebra.Polynomial.Degree.Operations
public import Mathlib.Algebra.Polynomial.Degree.Lemmas
public import Mathlib.Algebra.Polynomial.Monic
public import Mathlib.RingTheory.Polynomial.Resultant.Basic
import Mathlib.RingTheory.Multiplicity
public import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import Mathlib.Algebra.BigOperators.Ring.Multiset
public import Mathlib.Tactic.Ext

import Mathlib.GroupTheory.Sylow
import StacksFrontier.Algebra.Polynomial.PadicResultant
public import Mathlib.Algebra.Polynomial.Roots

/-! # Primary torsion in polynomial kernels

Constant shifts preserve a chosen prime-power torsion layer of the kernel. The resultant
controls the cardinalities of these layers through Sylow subgroups and eventual stabilization.
-/

@[expose] public section

section ProofImplementation

namespace AlgebraicCurves.Foundations.Algebra.Proofs.PrimaryResultantCardinality

namespace P2mLGlue

open Polynomial

section Primary

variable {H : Type*} [AddCommGroup H] [Finite H] (ℓ : ℕ) [hℓ : Fact ℓ.Prime]

omit [Finite H] hℓ in
private theorem primaryComponent_toSubgroup_eq_sylow (P : Sylow ℓ (Multiplicative H)) :
    (AddCommGroup.primaryComponent H ℓ).toSubgroup = P.toSubgroup := by
  have hcarrier : (AddCommGroup.primaryComponent H ℓ).toSubgroup =
      CommGroup.primaryComponent (Multiplicative H) ℓ := by
    ext x
    rfl
  rw [hcarrier]
  have hPS : P.toSubgroup ≤ CommGroup.primaryComponent (Multiplicative H) ℓ := by
    intro x hx
    obtain ⟨n, hn⟩ := P.isPGroup ⟨x, hx⟩
    exact CommGroup.mem_primaryComponent.mpr ⟨n, congrArg Subtype.val hn⟩
  exact (P.maximal_isPGroup.eq_of_le CommGroup.primaryComponent.isPGroup hPS).symm

theorem natCard_primaryComponent :
    Nat.card (AddCommGroup.primaryComponent H ℓ) = ℓ ^ (Nat.card H).factorization ℓ := by
  let P : Sylow ℓ (Multiplicative H) := default
  change Nat.card ((AddCommGroup.primaryComponent H ℓ).toSubgroup : Type _) =
    ℓ ^ (Nat.card (Multiplicative H)).factorization ℓ
  rw [primaryComponent_toSubgroup_eq_sylow ℓ P]
  exact P.card_eq_multiplicity

theorem pow_factorization_smul_eq_zero (x : H) (hx : x ∈ AddCommGroup.primaryComponent H ℓ) :
    ℓ ^ (Nat.card H).factorization ℓ • x = 0 := by
  let S := AddCommGroup.primaryComponent H ℓ
  let y : S := ⟨x, hx⟩
  rw [← natCard_primaryComponent (H := H) ℓ]
  have hy : Nat.card S • y = 0 := card_nsmul_eq_zero'
  exact congrArg Subtype.val hy

/-- The additive subgroup killed by the `m`th power of `ℓ`. -/
abbrev torsionPow (H : Type*) [AddCommGroup H] (ℓ m : ℕ) : AddSubgroup H :=
  AddSubgroup.torsionBy H ((ℓ ^ m : ℕ) : ℤ)
omit [Finite H] hℓ in
theorem mem_torsionPow {m : ℕ} {x : H} : x ∈ torsionPow H ℓ m ↔ ℓ ^ m • x = 0 :=
  AddSubgroup.torsionBy.nsmul_iff
omit [Finite H] hℓ in
private theorem torsionPow_mono {m n : ℕ} (h : m ≤ n) :
    torsionPow H ℓ m ≤ torsionPow H ℓ n :=
  Submodule.torsionBy_le_torsionBy_of_dvd _ _
    (Int.natCast_dvd_natCast.mpr (pow_dvd_pow ℓ h))
omit [Finite H] hℓ in
theorem torsionPow_le_primaryComponent (m : ℕ) :
    torsionPow H ℓ m ≤ AddCommGroup.primaryComponent H ℓ := fun _ hx ↦
  AddCommGroup.mem_primaryComponent.mpr ⟨m, (mem_torsionPow ℓ).mp hx⟩

theorem natCard_torsionPow_of_le (m : ℕ) (hm : (Nat.card H).factorization ℓ ≤ m) :
    Nat.card (torsionPow H ℓ m) = ℓ ^ (Nat.card H).factorization ℓ := by
  have heq : torsionPow H ℓ m = AddCommGroup.primaryComponent H ℓ := by
    refine le_antisymm (torsionPow_le_primaryComponent ℓ m) fun x hx ↦ ?_
    exact torsionPow_mono ℓ hm ((mem_torsionPow ℓ).mpr (pow_factorization_smul_eq_zero ℓ x hx))
  rw [heq, natCard_primaryComponent]

theorem pow_le_natCard_torsionPow (m : ℕ) (hm : m ≤ (Nat.card H).factorization ℓ) :
    ℓ ^ m ≤ Nat.card (torsionPow H ℓ m) := by
  have hdvd : ℓ ^ m ∣ Nat.card (Multiplicative H) :=
    (pow_dvd_pow ℓ hm).trans (Nat.ordProj_dvd (Nat.card H) ℓ)
  obtain ⟨S, hS⟩ := Sylow.exists_subgroup_card_pow_prime (G := Multiplicative H) ℓ hdvd
  let f (x : S) : torsionPow H ℓ m :=
    ⟨Multiplicative.toAdd (x : Multiplicative H), (mem_torsionPow ℓ).mpr (by
      have hx : x ^ ℓ ^ m = 1 := by rw [← hS]; exact pow_card_eq_one'
      change (x : Multiplicative H) ^ ℓ ^ m = 1
      exact congrArg Subtype.val hx)⟩
  rw [← hS]
  refine Nat.card_le_card_of_injective f fun _ _ h ↦ ?_
  exact Subtype.ext (congrArg (fun z : torsionPow H ℓ m ↦ (z : H)) h)

end Primary

section Padic

variable (ℓ : ℕ) [hℓ : Fact ℓ.Prime]

theorem factorization_eq_of_dvd_sub {a b : ℤ} (hb : b ≠ 0)
    (h : (ℓ : ℤ) ^ (b.natAbs.factorization ℓ + 1) ∣ a - b) :
    a ≠ 0 ∧ a.natAbs.factorization ℓ = b.natAbs.factorization ℓ := by
  have hbfin : FiniteMultiplicity (ℓ : ℤ) b := Int.finiteMultiplicity_iff.mpr
    ⟨by simpa only [Int.natAbs_natCast] using hℓ.out.ne_one, hb⟩
  have hbval : emultiplicity (ℓ : ℤ) b = (b.natAbs.factorization ℓ : ℕ∞) := by
    rw [hbfin.emultiplicity_eq_multiplicity, Nat.factorization_def _ hℓ.out,
      Int.multiplicity_natAbs]
  have hlt : emultiplicity (ℓ : ℤ) b < emultiplicity (ℓ : ℤ) (a - b) := by
    rw [hbval]
    exact (WithTop.coe_lt_coe.mpr (Nat.lt_succ_self _)).trans_le (le_emultiplicity_of_pow_dvd h)
  have he : emultiplicity (ℓ : ℤ) a = emultiplicity (ℓ : ℤ) b := by
    simpa only [sub_add_cancel] using emultiplicity_add_of_gt hlt
  have hafin : FiniteMultiplicity (ℓ : ℤ) a := finiteMultiplicity_iff_emultiplicity_ne_top.mpr
    (by rw [he]; exact finiteMultiplicity_iff_emultiplicity_ne_top.mp hbfin)
  refine ⟨(Int.finiteMultiplicity_iff.mp hafin).2, ?_⟩
  rw [Nat.factorization_def _ hℓ.out, Nat.factorization_def _ hℓ.out,
    Int.multiplicity_natAbs, Int.multiplicity_natAbs]
  exact multiplicity_eq_of_emultiplicity_eq he

end Padic

section Resultant

theorem dvd_resultant_add_C_sub (G P : ℤ[X]) (N : ℕ) (c : ℤ) :
    (N : ℤ) ∣ (G + C ((N : ℤ) * c)).resultant P - G.resultant P := by
  let φ : ℤ →+* ZMod N := Int.castRingHom (ZMod N)
  have hmap : (G + C ((N : ℤ) * c)).map φ = G.map φ := by
    rw [Polynomial.map_add, map_C, map_mul, map_natCast, ZMod.natCast_self, zero_mul, C_0,
      add_zero]
  have hres : φ (G.resultant P) = φ ((G + C ((N : ℤ) * c)).resultant P) := by
    rw [← resultant_map_map, ← resultant_map_map, natDegree_add_C, hmap]
  exact (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mp hres

theorem finite_setOf_resultant_add_C_eq_zero (G P : ℤ[X]) (hP : P.Monic) (N : ℤ) (hN : N ≠ 0) :
    {c : ℤ | (G + C (N * c)).resultant P = 0}.Finite := by
  let φ : ℤ →+* ℚ := Int.castRingHom ℚ
  have hφ : Function.Injective φ := Int.cast_injective
  let scale (c : ℤ) : ℚ := φ (N * c)
  have hscale : Function.Injective scale := fun a b h ↦ mul_left_cancel₀ hN (hφ h)
  have hfin := Stacks.Polynomial.finite_setOf_resultant_add_C_eq_zero (P.map φ) (G.map φ)
    (hP.map φ).ne_zero
  apply (hfin.preimage hscale.injOn).subset
  intro c hc
  let S := G + C (N * c)
  have hswap : P.resultant S = 0 := by
    have h := (resultant_comm S P S.natDegree P.natDegree).symm
    have hh : S.resultant P = 0 := hc
    rw [hh] at h
    exact (mul_eq_zero.mp h).resolve_left (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero))
  have hmap : (G.map φ + C (scale c)) = S.map φ := by
    change G.map φ + C (φ (N * c)) = (G + C (N * c)).map φ
    rw [Polynomial.map_add, map_C]
  change (P.map φ).resultant (G.map φ + C (scale c)) = 0
  rw [hmap, natDegree_map_eq_of_injective hφ, natDegree_map_eq_of_injective hφ, resultant_map_map,
    hswap, map_zero]

end Resultant

section Choice

variable (R : Type*) [CommRing R] [IsDomain R] (ℓ : ℕ) [hℓ : Fact ℓ.Prime]

omit hℓ in
theorem infinite_setOf_cast_ne_zero (hℓR : (ℓ : R) ≠ 0) (a : ℤ) (m : ℕ) :
    {c : ℤ | ((a + (ℓ : ℤ) ^ m * c : ℤ) : R) ≠ 0}.Infinite := by
  let d : ℤ := (ℓ : ℤ) ^ m
  have hd : (d : R) ≠ 0 := by
    change (((ℓ : ℤ) ^ m : ℤ) : R) ≠ 0
    rw [Int.cast_pow, Int.cast_natCast]
    exact pow_ne_zero m hℓR
  let good : Set ℤ := {c : ℤ | ((a + d * c : ℤ) : R) ≠ 0}
  let next : ℤ → ℤ := fun c ↦ c + 1
  have hnext : Function.Injective next := fun _ _ h ↦ add_right_cancel h
  have hcover : Set.univ ⊆ good ∪ next ⁻¹' good := by
    intro c _
    by_cases hc : ((a + d * c : ℤ) : R) = 0
    · right
      change ((a + d * (c + 1) : ℤ) : R) ≠ 0
      rw [mul_add, mul_one, ← add_assoc, Int.cast_add, hc, zero_add]
      exact hd
    · exact Or.inl hc
  change good.Infinite
  intro hfinite
  exact Set.infinite_univ ((hfinite.union (hfinite.preimage hnext.injOn)).subset hcover)

theorem exists_good (hℓR : (ℓ : R) ≠ 0) (G P : ℤ[X]) (hP : P.Monic) (m : ℕ) :
    ∃ c : ℤ, (((G + C (((ℓ ^ m : ℕ) : ℤ) * c)).coeff 0 : ℤ) : R) ≠ 0 ∧
      (G + C (((ℓ ^ m : ℕ) : ℤ) * c)).resultant P ≠ 0 := by
  let a : ℤ := ((ℓ ^ m : ℕ) : ℤ)
  let good : Set ℤ := {c | ((G.coeff 0 + (ℓ : ℤ) ^ m * c : ℤ) : R) ≠ 0}
  let bad : Set ℤ := {c | (G + C (a * c)).resultant P = 0}
  have hgood : good.Infinite := infinite_setOf_cast_ne_zero R ℓ hℓR (G.coeff 0) m
  have ha : a ≠ 0 := Int.natCast_ne_zero.mpr (pow_ne_zero _ hℓ.out.ne_zero)
  have hbad : bad.Finite := finite_setOf_resultant_add_C_eq_zero G P hP a ha
  obtain ⟨c, hc, hres⟩ := Set.not_subset.mp (fun hs : good ⊆ bad ↦ hgood (hbad.subset hs))
  refine ⟨c, ?_, hres⟩
  change ((G.coeff 0 + (ℓ : ℤ) ^ m * c : ℤ) : R) ≠ 0 at hc
  simpa only [coeff_add, coeff_C_zero, Int.natCast_pow] using hc

end Choice

section Assembly

variable {M : Type*} [AddCommGroup M] (T : M →+ M)

/-- The kernel of the polynomial `G` evaluated at the endomorphism `T`. -/
noncomputable abbrev kerG (G : ℤ[X]) : AddSubgroup M := (aeval (R := ℤ) T.toIntLinearMap
  G).toAddMonoidHom.ker

theorem mem_kerG {G : ℤ[X]} {x : M} : x ∈ kerG T G ↔ aeval (R := ℤ) T.toIntLinearMap G x = 0 :=
  Iff.rfl

theorem aeval_add_C_apply {G : ℤ[X]} {N : ℕ} {c : ℤ} {x : M} (hx : N • x = 0) :
    aeval (R := ℤ) T.toIntLinearMap (G + C ((N : ℤ) * c)) x = aeval (R := ℤ) T.toIntLinearMap G x
      := by
  have hzero : ((N : ℤ) * c) • x = 0 := by
    rw [mul_comm (N : ℤ) c, mul_smul, natCast_zsmul, hx, smul_zero]
  simp only [map_add, aeval_C, LinearMap.add_apply, Algebra.algebraMap_eq_smul_one,
    LinearMap.smul_apply, one_apply_eq_self, hzero, add_zero]

variable (ℓ : ℕ) [hℓ : Fact ℓ.Prime]

omit hℓ in
theorem level_eq (G : ℤ[X]) (m : ℕ) (c : ℤ) :
    kerG T G ⊓ torsionPow M ℓ m = kerG T (G + C (((ℓ ^ m : ℕ) : ℤ) * c)) ⊓ torsionPow M ℓ m := by
  ext x
  simp only [AddSubgroup.mem_inf, mem_kerG, mem_torsionPow]
  exact and_congr_left fun hx ↦ by rw [aeval_add_C_apply T hx]
omit hℓ in
/-- Identifies the `ℓ ^ m`-torsion in `S` with its intersection with the torsion in `M`. -/
noncomputable def levelEquiv (S : AddSubgroup M) (m : ℕ) :
    torsionPow S ℓ m ≃ (S ⊓ torsionPow M ℓ m : AddSubgroup M) := by
  let e : torsionPow S ℓ m ≃ {x : S // (x : M) ∈ torsionPow M ℓ m} :=
    Equiv.subtypeEquivRight fun x ↦ by
      simp only [mem_torsionPow]
      constructor
      · intro hx
        simpa only [AddSubgroupClass.coe_nsmul, ZeroMemClass.coe_zero] using congrArg Subtype.val hx
      · intro hx
        apply Subtype.ext
        simpa only [AddSubgroupClass.coe_nsmul, ZeroMemClass.coe_zero] using hx
  exact e.trans (Equiv.subtypeSubtypeEquivSubtypeInter (· ∈ S) (· ∈ torsionPow M ℓ m))
omit hℓ in
theorem natCard_level (G : ℤ[X]) (m : ℕ) (c : ℤ) :
    Nat.card (torsionPow (kerG T G) ℓ m) =
      Nat.card (torsionPow (kerG T (G + C (((ℓ ^ m : ℕ) : ℤ) * c))) ℓ m) := by
  let Q := G + C (((ℓ ^ m : ℕ) : ℤ) * c)
  calc
    Nat.card (torsionPow (kerG T G) ℓ m) = Nat.card (kerG T G ⊓ torsionPow M ℓ m : AddSubgroup M) :=
      Nat.card_congr (levelEquiv ℓ (kerG T G) m)
    _ = Nat.card (kerG T Q ⊓ torsionPow M ℓ m : AddSubgroup M) := by rw [level_eq T ℓ G m c]
    _ = Nat.card (torsionPow (kerG T Q) ℓ m) := Nat.card_congr (levelEquiv ℓ (kerG T Q) m).symm
omit hℓ in
theorem kerG_one : kerG T (1 : ℤ[X]) = ⊥ := by
  rw [kerG, map_one]
  exact AddMonoidHom.ker_id
variable (P : ℤ[X]) (hP : P.Monic) (R : Type*) [CommRing R] [IsDomain R]

include hP in
/-- A monic constant shift realizing the kernel count while preserving the chosen torsion layer. -/
private theorem exists_shift_with_kernel_count (hℓR : (ℓ : R) ≠ 0)
    (hcount : ∀ Q : ℤ[X], Q.Monic → ((Q.coeff 0 : ℤ) : R) ≠ 0 →
      Q.resultant P ≠ 0 → Nat.card (kerG T Q) = (Q.resultant P).natAbs)
    (G : ℤ[X]) (hG : G.Monic) (hdegree : G.natDegree ≠ 0) (n : ℕ) :
    ∃ Q : ℤ[X], Q.resultant P ≠ 0 ∧ (ℓ : ℤ) ^ n ∣ Q.resultant P - G.resultant P ∧
      Nat.card (kerG T Q) = (Q.resultant P).natAbs ∧
      Nat.card (torsionPow (kerG T G) ℓ n) = Nat.card (torsionPow (kerG T Q) ℓ n) := by
  obtain ⟨c, hcoeff, hres⟩ := exists_good R ℓ hℓR G P hP n
  let a : ℤ := ((ℓ ^ n : ℕ) : ℤ) * c
  let Q := G + C a
  have hlower : (C a).degree < G.degree := degree_C_le.trans_lt (by
    rw [degree_eq_natDegree hG.ne_zero]
    exact_mod_cast Nat.pos_of_ne_zero hdegree)
  have hcong : (ℓ : ℤ) ^ n ∣ Q.resultant P - G.resultant P := by
    rw [← Int.natCast_pow]
    exact dvd_resultant_add_C_sub G P (ℓ ^ n) c
  exact ⟨Q, hres, hcong, hcount Q (hG.add_of_left hlower) hcoeff hres, natCard_level T ℓ G n c⟩

include hP in
theorem primaryComponent_cardinality_from_resultant (hℓR : (ℓ : R) ≠ 0)
    (hcount : ∀ Q : ℤ[X], Q.Monic → ((Q.coeff 0 : ℤ) : R) ≠ 0 →
      Q.resultant P ≠ 0 → Nat.card (kerG T Q) = (Q.resultant P).natAbs)
    (G : ℤ[X]) (hG : G.Monic) :
    (G.resultant P ≠ 0 → Nat.card (AddCommGroup.primaryComponent (kerG T G) ℓ) =
      ℓ ^ ((G.resultant P).natAbs.factorization ℓ)) ∧
    (G.resultant P = 0 → ¬ Finite (AddCommGroup.primaryComponent (kerG T G) ℓ)) := by
  by_cases hdegree : G.natDegree = 0
  · obtain rfl := hG.natDegree_eq_zero.mp hdegree
    have hresOne : (1 : ℤ[X]).resultant P = 1 := by
      change (C 1 : ℤ[X]).resultant P _ _ = 1
      rw [natDegree_one, resultant_C_zero_left, one_pow]
    have : Subsingleton (kerG T (1 : ℤ[X])) := by
      rw [kerG_one]
      infer_instance
    constructor
    · intro _
      rw [hresOne]
      simpa only [Int.natAbs_one, Nat.factorization_one, FunLike.coe_zero, Pi.zero_apply, pow_zero]
        using (Nat.card_unique (α := AddCommGroup.primaryComponent (kerG T (1 : ℤ[X])) ℓ))
    · intro hres
      exact (one_ne_zero (hresOne.symm.trans hres)).elim
  constructor
  · intro hres
    let v := (G.resultant P).natAbs.factorization ℓ
    let m := v + 1
    have hcard (n : ℕ) (hn : m ≤ n) : Nat.card (torsionPow (kerG T G) ℓ n) = ℓ ^ v := by
      obtain ⟨Q, hQres, hQcong, hQcard, hQlevel⟩ :=
        exists_shift_with_kernel_count T ℓ P hP R hℓR hcount G hG hdegree n
      have hQval : (Q.resultant P).natAbs.factorization ℓ = v :=
        (factorization_eq_of_dvd_sub ℓ hres ((pow_dvd_pow (ℓ : ℤ) hn).trans hQcong)).2
      have : Finite (kerG T Q) :=
        Nat.finite_of_card_ne_zero (by rw [hQcard]; exact Int.natAbs_ne_zero.mpr hQres)
      have hbound : (Nat.card (kerG T Q)).factorization ℓ ≤ n := by
        rw [hQcard, hQval]
        exact (Nat.le_succ v).trans hn
      rw [hQlevel, natCard_torsionPow_of_le ℓ n hbound, hQcard, hQval]
    have hstable : torsionPow (kerG T G) ℓ m = AddCommGroup.primaryComponent (kerG T G) ℓ := by
      refine le_antisymm (torsionPow_le_primaryComponent ℓ m) fun x hx ↦ ?_
      obtain ⟨k, hk⟩ := AddCommGroup.mem_primaryComponent.mp hx
      let n := max m k
      have hmn : m ≤ n := le_max_left m k
      have hncard := hcard n hmn
      have : Finite (torsionPow (kerG T G) ℓ n) :=
        Nat.finite_of_card_ne_zero (by rw [hncard]; exact pow_ne_zero v hℓ.out.ne_zero)
      have heq : torsionPow (kerG T G) ℓ m = torsionPow (kerG T G) ℓ n :=
        AddSubgroup.eq_of_le_of_card_ge (torsionPow_mono ℓ hmn) (by rw [hcard m le_rfl, hncard])
      rw [heq]
      exact torsionPow_mono ℓ (le_max_right m k) ((mem_torsionPow ℓ).mpr hk)
    rw [← hstable, hcard m le_rfl]
  · intro hres
    have hlower (n : ℕ) : ℓ ^ n ≤ Nat.card (torsionPow (kerG T G) ℓ n) := by
      obtain ⟨Q, hQres, hQcong, hQcard, hQlevel⟩ :=
        exists_shift_with_kernel_count T ℓ P hP R hℓR hcount G hG hdegree n
      have hQpos : (Q.resultant P).natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hQres
      have : Finite (kerG T Q) := Nat.finite_of_card_ne_zero (hQcard ▸ hQpos)
      have hdvd := Int.natAbs_dvd_natAbs.mpr (show (ℓ : ℤ) ^ n ∣ Q.resultant P by
        simpa only [hres, sub_zero] using hQcong)
      rw [Int.natAbs_pow, Int.natAbs_natCast] at hdvd
      have hval : n ≤ (Nat.card (kerG T Q)).factorization ℓ := hQcard ▸
        (Nat.Prime.pow_dvd_iff_le_factorization hℓ.out hQpos).mp hdvd
      rw [hQlevel]
      exact pow_le_natCard_torsionPow ℓ n hval
    intro hfinite
    let : Finite (AddCommGroup.primaryComponent (kerG T G) ℓ) := hfinite
    let n := Nat.card (AddCommGroup.primaryComponent (kerG T G) ℓ)
    exact (Nat.not_lt_of_ge ((hlower n).trans
      (AddSubgroup.card_le_of_le (torsionPow_le_primaryComponent ℓ n))))
        (Nat.lt_pow_self hℓ.out.one_lt)

end Assembly

end P2mLGlue
end AlgebraicCurves.Foundations.Algebra.Proofs.PrimaryResultantCardinality

namespace AddCommGroup

open _root_.AlgebraicCurves.Foundations.Algebra.Proofs.PrimaryResultantCardinality


theorem natCard_primaryComponent_ker_aeval_of_forall_natCard_ker_aeval_eq_natAbs_resultant
    {M : Type*} [AddCommGroup M] (T : M →+ M) (P : Polynomial ℤ) (hP : P.Monic)
    (R : Type*) [CommRing R] [IsDomain R]
    (h : ∀ G : Polynomial ℤ, G.Monic → ((G.coeff 0 : ℤ) : R) ≠ 0 →
        (G.resultant P ≠ 0 →
          Nat.card (Polynomial.aeval (R := ℤ) T.toIntLinearMap G).toAddMonoidHom.ker =
            (G.resultant P).natAbs) ∧
        (G.resultant P = 0 →
          ¬ Finite (Polynomial.aeval (R := ℤ) T.toIntLinearMap G).toAddMonoidHom.ker))
    (G : Polynomial ℤ) (hG : G.Monic) (ℓ : ℕ) [Fact ℓ.Prime] (hℓ : (ℓ : R) ≠ 0) :
    (G.resultant P ≠ 0 →
      Nat.card (AddCommGroup.primaryComponent
        (Polynomial.aeval (R := ℤ) T.toIntLinearMap G).toAddMonoidHom.ker ℓ) =
        ℓ ^ ((G.resultant P).natAbs.factorization ℓ)) ∧
    (G.resultant P = 0 →
      ¬ Finite (AddCommGroup.primaryComponent
        (Polynomial.aeval (R := ℤ) T.toIntLinearMap G).toAddMonoidHom.ker ℓ)) :=
  P2mLGlue.primaryComponent_cardinality_from_resultant T ℓ P hP R hℓ
    (fun Q hQ hc hres ↦ (h Q hQ hc).1 hres) G hG
end AddCommGroup
end ProofImplementation
