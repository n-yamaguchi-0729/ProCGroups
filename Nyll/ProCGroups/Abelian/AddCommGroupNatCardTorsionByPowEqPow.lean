/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.Algebra.Module.Torsion.Basic
public import Mathlib.Algebra.Ring.GeomSum
public import Mathlib.Algebra.Ring.Hom.Defs
public import Mathlib.Tactic.Ext
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring.RingNF

import Mathlib.Algebra.Group.Subgroup.Ker
import Mathlib.Algebra.Order.Ring.Pow
import Mathlib.GroupTheory.Index
import Nyll.ProCGroups.Abelian.SubmoduleFiniteTorsionByPow

/-! # Exact torsion-layer cardinalities from fixed-point growth

A geometric sum sends the fixed points of one prime-power iterate to the fixed points
of the preceding one. Its kernel is the first torsion layer. The resulting exponent bound
compares the growth of fixed-point counts with that of each successive torsion layer.
-/

@[expose] public section

section ProofImplementation

namespace AlgebraicCurves.Foundations.Algebra.Proofs
namespace AddCommGroup_natCard_torsionBy_pow_eq_pow_of_natCard_fixed_primaryComponent

namespace P2mTorsionGrowth

open AddSubgroup Function

section General

variable {A : Type*} [AddCommGroup A]

/-- The subgroup of elements annihilated by multiplication by `m`. -/
abbrev tor (A : Type*) [AddCommGroup A] (m : ℕ) : AddSubgroup A :=
  AddSubgroup.torsionBy A (m : ℤ)

theorem mem_tor {m : ℕ} {x : A} : x ∈ tor A m ↔ m • x = 0 :=
  AddSubgroup.torsionBy.nsmul_iff

private theorem tor_addSubgroupOf (S : AddSubgroup A) (m : ℕ) :
    tor S m = (tor A m).addSubgroupOf S := by
  ext x
  rw [mem_tor, AddSubgroup.mem_addSubgroupOf, mem_tor]
  exact ⟨fun h ↦ congrArg Subtype.val h, fun h ↦ Subtype.ext h⟩

theorem tor_le_tor_mul (m m' : ℕ) : tor A m ≤ tor A (m' * m) := by
  have h : (m : ℤ) ∣ ((m' * m : ℕ) : ℤ) := by
    exact ⟨(m' : ℤ), by rw [Nat.cast_mul, mul_comm]⟩
  exact Submodule.torsionBy_le_torsionBy_of_dvd (M := A) _ _ h

theorem finite_of_le {H K : AddSubgroup A} (h : H ≤ K) [Finite K] : Finite H :=
  Finite.of_injective _ (AddSubgroup.inclusion_injective h)

theorem card_ker_mul_le {B : Type*} [AddCommGroup B] (f g : AddMonoid.End B)
    [Finite (f : B →+ B).ker] [Finite (g : B →+ B).ker] :
    Finite ((f * g : AddMonoid.End B) : B →+ B).ker ∧
      Nat.card ((f * g : AddMonoid.End B) : B →+ B).ker ≤
        Nat.card (f : B →+ B).ker * Nat.card (g : B →+ B).ker := by
  let F : B →+ B := f
  let G : B →+ B := g
  let K := (F.comp G).ker
  change Finite K ∧ Nat.card K ≤ Nat.card F.ker * Nat.card G.ker
  let restrict : K →+ F.ker :=
    (G.comp K.subtype).codRestrict F.ker (fun x ↦ x.property)
  have hGK : G.ker ≤ K := by
    intro x hx
    change F (G x) = 0
    rw [AddMonoidHom.mem_ker.mp hx, map_zero]
  have hker : restrict.ker = G.ker.addSubgroupOf K := by
    ext x
    change restrict x = 0 ↔ G (x : B) = 0
    exact ⟨fun h ↦ congrArg Subtype.val h, fun h ↦ Subtype.ext h⟩
  let e : restrict.ker ≃+ G.ker := hker ▸ AddSubgroup.addSubgroupOfEquivOfLe hGK
  have : Finite restrict.ker := Finite.of_equiv _ e.toEquiv.symm
  have : Finite restrict.range := Finite.of_injective Subtype.val Subtype.val_injective
  have hcard : Nat.card restrict.ker * Nat.card restrict.range = Nat.card K :=
    AddSubgroup.card_ker_mul_card_range restrict
  refine ⟨(Nat.card_pos_iff.mp (hcard ▸ Nat.mul_pos Nat.card_pos Nat.card_pos)).2, ?_⟩
  rw [← hcard, Nat.card_congr e.toEquiv, mul_comm (Nat.card G.ker)]
  exact Nat.mul_le_mul_right _ (Nat.card_le_card_of_injective Subtype.val Subtype.val_injective)

end General

section Layers

variable {A : Type*} [AddCommGroup A] (ℓ : ℕ)

/-- The subgroup of elements annihilated by `ℓ ^ n`. -/
abbrev T (n : ℕ) : AddSubgroup A := tor A (ℓ ^ n)

theorem T_mono {n m : ℕ} (h : n ≤ m) : T (A := A) ℓ n ≤ T ℓ m :=
  Submodule.torsionBy_le_torsionBy_of_dvd _ _ (Int.natCast_dvd_natCast.mpr (pow_dvd_pow ℓ h))

theorem T_le_succ (n : ℕ) : T (A := A) ℓ n ≤ T ℓ (n + 1) :=
  T_mono ℓ (Nat.le_succ n)

theorem T_zero : T (A := A) ℓ 0 = ⊥ := by
  change (Submodule.torsionBy ℤ A ((ℓ ^ 0 : ℕ) : ℤ)).toAddSubgroup = ⊥
  rw [pow_zero, Nat.cast_one, Submodule.torsionBy_one]
  rfl

/-- Multiplication by `ℓ ^ n` on the `(n + 1)`st torsion layer, with values in `A`. -/
def layMap (n : ℕ) : T (A := A) ℓ (n + 1) →+ A :=
  (ℓ ^ n) • (T ℓ (n + 1)).subtype

@[scoped simp] theorem layMap_apply (n : ℕ) (x : T (A := A) ℓ (n + 1)) :
    layMap ℓ n x = ℓ ^ n • (x : A) := rfl

/-- The image in `A` of the `(n + 1)`st torsion layer under multiplication by `ℓ ^ n`. -/
def I (n : ℕ) : AddSubgroup A := (layMap (A := A) ℓ n).range

theorem mem_I {n : ℕ} {x : A} :
    x ∈ I ℓ n ↔ ∃ y : A, ℓ ^ (n + 1) • y = 0 ∧ ℓ ^ n • y = x := by
  constructor
  · rintro ⟨⟨y, hy⟩, rfl⟩
    exact ⟨y, (mem_tor.mp hy), rfl⟩
  · rintro ⟨y, hy, rfl⟩
    exact ⟨⟨y, mem_tor.mpr hy⟩, rfl⟩

theorem I_le_T_one (n : ℕ) : I (A := A) ℓ n ≤ T ℓ 1 := by
  intro x hx
  obtain ⟨y, hy, rfl⟩ := (mem_I ℓ).mp hx
  apply mem_tor.mpr
  rw [pow_one, ← mul_nsmul', ← pow_succ']
  exact hy

theorem I_succ_le (n : ℕ) : I (A := A) ℓ (n + 1) ≤ I ℓ n := by
  intro x hx
  obtain ⟨y, hy, rfl⟩ := (mem_I ℓ).mp hx
  refine (mem_I ℓ).mpr ⟨ℓ • y, ?_, ?_⟩
  · rw [← mul_nsmul', ← pow_succ, hy]
  · rw [← mul_nsmul', ← pow_succ]

theorem I_antitone : Antitone (I (A := A) ℓ) := antitone_nat_of_succ_le (I_succ_le ℓ)

theorem ker_layMap (n : ℕ) :
    (layMap (A := A) ℓ n).ker = (T ℓ n).addSubgroupOf (T ℓ (n + 1)) := by
  ext x
  rw [AddMonoidHom.mem_ker, mem_addSubgroupOf, layMap_apply, mem_tor]

theorem card_T_succ (n : ℕ) :
    Nat.card (T (A := A) ℓ (n + 1)) = Nat.card (I (A := A) ℓ n) * Nat.card (T (A := A) ℓ n) := by
  rw [← AddSubgroup.card_ker_mul_card_range (layMap ℓ n), ker_layMap,
    Nat.card_congr (addSubgroupOfEquivOfLe (T_le_succ ℓ n)).toEquiv]
  exact mul_comm _ _

variable [hℓ : Fact ℓ.Prime]

omit hℓ in
theorem finite_T [Finite (tor A ℓ)] (n : ℕ) : Finite (T (A := A) ℓ n) := by
  change Finite (Submodule.torsionBy ℤ A ((ℓ ^ n : ℕ) : ℤ))
  rw [Nat.cast_pow]
  exact Submodule.finite_torsionBy_pow_of_finite_torsionBy (ℓ : ℤ)
    (inferInstanceAs (Finite (tor A ℓ))) n

omit hℓ in
theorem finite_I [Finite (tor A ℓ)] (n : ℕ) : Finite (I (A := A) ℓ n) := by
  have : Finite (T (A := A) ℓ 1) := finite_T ℓ 1
  exact finite_of_le (I_le_T_one ℓ n)
omit hℓ in
theorem card_I_le [Finite (tor A ℓ)] (n : ℕ) : Nat.card (I (A := A) ℓ n) ≤ Nat.card (tor A ℓ) := by
  have h := I_le_T_one (A := A) ℓ n
  rw [T, pow_one] at h
  exact card_le_of_le h
omit hℓ in
theorem exists_stable [Finite (tor A ℓ)] :
    ∃ n₀ : ℕ, ∀ n, n₀ ≤ n → I (A := A) ℓ n = I ℓ n₀ := by
  classical
  let e : ℕ → ℕ := fun n => Nat.card (I (A := A) ℓ n)
  let n₀ := Function.argmin e
  refine ⟨n₀, fun n hn => ?_⟩
  have := finite_I (A := A) ℓ n₀
  exact eq_of_le_of_card_ge (I_antitone ℓ hn) (by
    change e n₀ ≤ e n
    exact Function.argmin_le e n)

end Layers

section Divisible

variable {H : Type*} [AddCommGroup H] (ℓ : ℕ) [hℓ : Fact ℓ.Prime]

/-- The kernel of an additive endomorphism of `H`. -/
abbrev eker (f : AddMonoid.End H) : AddSubgroup H := (f : H →+ H).ker

private theorem mem_eker_sub_one (f : AddMonoid.End H) {x : H} :
    x ∈ eker (f - 1) ↔ f x = x := by
  change f x - x = 0 ↔ f x = x
  exact sub_eq_zero
omit hℓ in
theorem bijective_one_add (hprim : ∀ x : H, ∃ m : ℕ, ℓ ^ m • x = 0) (N : AddMonoid.End H) :
    Function.Bijective (1 + (ℓ : AddMonoid.End H) * N : AddMonoid.End H) := by
  let u : AddMonoid.End H := (ℓ : AddMonoid.End H) * -N
  have hu : (1 + (ℓ : AddMonoid.End H) * N : AddMonoid.End H) = 1 - u := by
    change _ = 1 - (ℓ : AddMonoid.End H) * -N
    rw [mul_neg, sub_neg_eq_add]
  have hkill (x : H) : ∃ m : ℕ, (u ^ m) x = 0 := by
    obtain ⟨m, hm⟩ := hprim x
    have hc : Commute (ℓ : AddMonoid.End H) (-N) := Nat.cast_commute ℓ (-N)
    refine ⟨m, ?_⟩
    change (((ℓ : AddMonoid.End H) * -N) ^ m) x = 0
    rw [hc.eq, hc.symm.mul_pow, ← Nat.cast_pow]
    change ((-N) ^ m) (((ℓ ^ m : ℕ) : AddMonoid.End H) x) = 0
    rw [AddMonoid.End.natCast_apply, hm, map_zero]
  rw [hu]
  constructor
  · intro x y hxy
    obtain ⟨m, hm⟩ := hkill (x - y)
    have hzero : (1 - u) (x - y) = 0 := by rw [map_sub, hxy, sub_self]
    have h := DFunLike.congr_fun (geom_sum_mul_neg u m) (x - y)
    change (∑ i ∈ Finset.range m, u ^ i) ((1 - u) (x - y)) =
      (x - y) - (u ^ m) (x - y) at h
    rw [hzero, map_zero, hm, sub_zero] at h
    exact sub_eq_zero.mp h.symm
  · have lift (m : ℕ) (y : H) (hy : (u ^ m) y = 0) : ∃ z, (1 - u) z = y := by
      induction m generalizing y with
      | zero =>
        have : y = 0 := hy
        exact ⟨0, (map_zero (1 - u)).trans this.symm⟩
      | succ m ih =>
        have hy' : (u ^ m) (u y) = 0 := by
          change ((u ^ m) * u) y = 0
          rwa [← pow_succ]
        obtain ⟨z, hz⟩ := ih (u y) hy'
        refine ⟨y + z, ?_⟩
        rw [map_add, hz]
        exact sub_add_cancel y (u y)
    intro y
    obtain ⟨m, hm⟩ := hkill y
    exact lift m y hm
private theorem norm_annihilates_iff {H : Type*} [AddCommGroup H] (ℓ : ℕ)
    (σ : AddMonoid.End H) (hσ : ∀ x : H, ℓ ^ 2 • x = 0 → σ x = x)
    (x : H) (hx : ∃ n : ℕ, ℓ ^ n • x = 0) :
    (∑ j ∈ Finset.range ℓ, σ ^ j) x = 0 ↔ ℓ • x = 0 := by
  let δ := σ - 1
  let B : AddMonoid.End H := ∑ i ∈ Finset.range ℓ, ∑ j ∈ Finset.range i, σ ^ j
  have hnorm : ∑ j ∈ Finset.range ℓ, σ ^ j = (ℓ : AddMonoid.End H) + B * δ := by
    have hσ' : δ + 1 = σ := sub_add_cancel σ 1
    calc
      _ = ∑ i ∈ Finset.range ℓ, ((∑ j ∈ Finset.range i, σ ^ j) * δ + 1) :=
        Finset.sum_congr rfl fun i _ ↦ by simpa only [hσ'] using (geom_sum_mul_add δ i).symm
      _ = _ := by
        rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, ← Finset.sum_mul]
        change B * δ + ℓ • (1 : AddMonoid.End H) = _
        rw [nsmul_eq_mul, mul_one, add_comm]
  rw [hnorm]
  change ℓ • x + B (δ x) = 0 ↔ _
  refine ⟨fun hz ↦ ?_, fun h ↦ ?_⟩
  · obtain ⟨n, hn⟩ := hx
    induction n with
    | zero => rw [pow_zero, one_nsmul] at hn; rw [hn, smul_zero]
    | succ n ih =>
      cases n with
      | zero => simpa only [zero_add, pow_one] using hn
      | succ n =>
        have hδ : ℓ ^ n • δ x = 0 := by
          rw [← map_nsmul]
          change σ (ℓ ^ n • x) - ℓ ^ n • x = 0
          rw [hσ, sub_self]
          rw [← mul_smul, ← pow_add, Nat.add_comm 2 n]
          exact hn
        apply ih
        have h := congrArg (fun z : H ↦ ℓ ^ n • z) hz
        rw [smul_add, ← mul_smul, ← pow_succ, ← map_nsmul, hδ, map_zero, add_zero, smul_zero] at h
        exact h
  · have hδ : δ x = 0 := sub_eq_zero.mpr (hσ x (by rw [pow_two, mul_smul, h, smul_zero]))
    rw [h, hδ, map_zero, add_zero]

end Divisible

theorem le_of_forall_mul_pow_le {a b C D : ℕ} (hD : 0 < D) (h : ∀ k : ℕ, D * a ^ k ≤ C * b ^ k) :
    a ≤ b := by
  by_contra! hab
  have hu (n : ℕ) : a ^ n ≤ C * b ^ n :=
    (Nat.le_mul_of_pos_left _ hD).trans (h n)
  rcases Nat.eq_zero_or_pos b with rfl | hb
  · have h1 := hu 1
    rw [pow_one, pow_one, mul_zero] at h1
    omega
  let n := C * b
  have hBern := pow_add_mul_le_add_pow (R := ℕ) (a := b) (b := 1)
    (Nat.zero_le _) (Nat.zero_le _) (n + 1)
  simp only [Nat.cast_id, Nat.add_sub_cancel, mul_one] at hBern
  have hbounds : b ^ n * (b + (n + 1)) ≤ b ^ n * n := calc
    _ = b ^ (n + 1) + (n + 1) * b ^ n := by
      rw [pow_succ]
      ring
    _ ≤ (b + 1) ^ (n + 1) := hBern
    _ ≤ a ^ (n + 1) := Nat.pow_le_pow_left hab _
    _ ≤ C * b ^ (n + 1) := hu _
    _ = _ := by
      rw [pow_succ]
      dsimp [n]
      ring
  exact (Nat.not_succ_le_self n) <|
    (Nat.le_add_left (n + 1) b).trans (Nat.le_of_mul_le_mul_left hbounds (pow_pos hb n))

end P2mTorsionGrowth

namespace P2mTorsionGrowth

open AddSubgroup Function

section Assembly

variable {A : Type*} [AddCommGroup A] (ℓ : ℕ) [hℓ : Fact ℓ.Prime]

/-- The `ℓ`-primary component of `A`. -/
abbrev Pr : AddSubgroup A := AddCommGroup.primaryComponent A ℓ

/-- The image of the `ℓ`-primary component under multiplication by `ℓ ^ n₀`. -/
def Hs (n₀ : ℕ) : AddSubgroup A := (Pr (A := A) ℓ).map (nsmulAddMonoidHom (ℓ ^ n₀))
omit hℓ in
theorem mem_Hs {n₀ : ℕ} {x : A} :
    x ∈ Hs (A := A) ℓ n₀ ↔ ∃ y : A, y ∈ Pr (A := A) ℓ ∧ ℓ ^ n₀ • y = x := by
  rw [Hs, mem_map]
  simp only [nsmulAddMonoidHom_apply]
omit hℓ in
theorem Hs_le_Pr (n₀ : ℕ) : Hs (A := A) ℓ n₀ ≤ Pr ℓ := by
  intro x hx
  obtain ⟨y, hy, rfl⟩ := (mem_Hs ℓ).mp hx
  exact AddSubgroup.nsmul_mem _ hy _
omit hℓ in
theorem map_mem_Pr (σ : A →+ A) {x : A} (hx : x ∈ Pr (A := A) ℓ) : σ x ∈ Pr (A := A) ℓ := by
  obtain ⟨m, hm⟩ := AddCommGroup.mem_primaryComponent.mp hx
  exact AddCommGroup.mem_primaryComponent.mpr ⟨m, by rw [← map_nsmul, hm, map_zero]⟩
omit hℓ in
theorem map_mem_Hs (σ : A →+ A) {n₀ : ℕ} {x : A} (hx : x ∈ Hs (A := A) ℓ n₀) :
    σ x ∈ Hs (A := A) ℓ n₀ := by
  obtain ⟨y, hy, rfl⟩ := (mem_Hs ℓ).mp hx
  exact (mem_Hs ℓ).mpr ⟨σ y, map_mem_Pr ℓ σ hy, (map_nsmul σ (ℓ ^ n₀) y).symm⟩

private abbrev imageLayer (j n : ℕ) : AddSubgroup A := Hs (A := A) ℓ j ⊓ T ℓ n

omit hℓ in
private theorem imageLayer_one (j : ℕ) : imageLayer (A := A) ℓ j 1 = I ℓ j := by
  ext x
  change x ∈ Hs (A := A) ℓ j ⊓ tor A (ℓ ^ 1) ↔ x ∈ I ℓ j
  rw [mem_inf, mem_Hs, mem_tor, pow_one, mem_I]
  constructor
  · rintro ⟨⟨y, _, rfl⟩, hy⟩
    exact ⟨y, by rwa [pow_succ', mul_nsmul'], rfl⟩
  · rintro ⟨y, hy, rfl⟩
    exact ⟨⟨y, AddCommGroup.mem_primaryComponent.mpr ⟨j + 1, hy⟩, rfl⟩,
      by rwa [← mul_nsmul', ← pow_succ']⟩

omit hℓ in
private theorem imageLayer_card_succ (j n : ℕ) :
    Nat.card (imageLayer (A := A) ℓ j (n + 1)) =
      Nat.card (I (A := A) ℓ j) * Nat.card (imageLayer (A := A) ℓ (j + 1) n) := by
  let f : imageLayer (A := A) ℓ j (n + 1) →+ imageLayer (A := A) ℓ (j + 1) n :=
    ((nsmulAddMonoidHom ℓ).comp (imageLayer (A := A) ℓ j (n + 1)).subtype).codRestrict _
      fun x ↦ by
        change ℓ • (x : A) ∈ Hs (A := A) ℓ (j + 1) ⊓ T ℓ n
        obtain ⟨y, hy, hxy⟩ := (mem_Hs ℓ).mp x.property.1
        exact ⟨(mem_Hs ℓ).mpr ⟨y, hy, by rw [pow_succ', mul_nsmul', hxy]⟩,
          mem_tor.mpr (by rw [← mul_nsmul', ← pow_succ]; exact mem_tor.mp x.property.2)⟩
  have hsurj : Function.Surjective f := by
    intro x
    obtain ⟨y, hy, hxy⟩ := (mem_Hs ℓ).mp x.property.1
    have hx : ℓ • (ℓ ^ j • y) = (x : A) := by rwa [← mul_nsmul', ← pow_succ']
    let z : imageLayer (A := A) ℓ j (n + 1) :=
      ⟨ℓ ^ j • y, (mem_Hs ℓ).mpr ⟨y, hy, rfl⟩,
        mem_tor.mpr (by rw [pow_succ, mul_nsmul', hx]; exact mem_tor.mp x.property.2)⟩
    exact ⟨z, Subtype.ext hx⟩
  have hker : f.ker = (imageLayer (A := A) ℓ j 1).addSubgroupOf (imageLayer (A := A) ℓ j (n +
    1)) := by
    ext x
    rw [AddMonoidHom.mem_ker, mem_addSubgroupOf, mem_inf, mem_tor, pow_one]
    exact ⟨fun h ↦ ⟨x.property.1, congrArg Subtype.val h⟩, fun h ↦ Subtype.ext h.2⟩
  have hle : imageLayer (A := A) ℓ j 1 ≤ imageLayer (A := A) ℓ j (n + 1) :=
    inf_le_inf_left _ (T_mono ℓ (Nat.succ_le_succ (Nat.zero_le n)))
  rw [← AddSubgroup.card_ker_mul_card_of_surjective hsurj, hker,
    Nat.card_congr (AddSubgroup.addSubgroupOfEquivOfLe hle).toEquiv, imageLayer_one]

variable [Finite (tor A ℓ)]

omit hℓ in
private theorem Hs_props {n₀ : ℕ} (hn₀ : ∀ n, n₀ ≤ n → I (A := A) ℓ n = I ℓ n₀) :
    (∀ x ∈ Hs (A := A) ℓ n₀, ∃ y ∈ Hs (A := A) ℓ n₀, ℓ • y = x) ∧
    Hs (A := A) ℓ n₀ ⊓ tor A ℓ = I ℓ n₀ := by
  have hcard (n : ℕ) : ∀ j, n₀ ≤ j →
      Nat.card (imageLayer (A := A) ℓ j n) = Nat.card (I (A := A) ℓ n₀) ^ n := by
    induction n with
    | zero =>
      intro j _
      change Nat.card (Hs (A := A) ℓ j ⊓ T ℓ 0 : AddSubgroup A) = _
      rw [T_zero, inf_bot_eq, card_bot, pow_zero]
    | succ n ih =>
      intro j hj
      rw [imageLayer_card_succ, hn₀ j hj, ih (j + 1) (hj.trans (Nat.le_succ j)), pow_succ']
  have hsub : Hs (A := A) ℓ (n₀ + 1) ≤ Hs ℓ n₀ := by
    intro x hx
    obtain ⟨y, hy, hyx⟩ := (mem_Hs ℓ).mp hx
    exact (mem_Hs ℓ).mpr ⟨ℓ • y, AddSubgroup.nsmul_mem _ hy _, by rwa [← mul_nsmul', ← pow_succ]⟩
  have hstable (n : ℕ) : imageLayer (A := A) ℓ (n₀ + 1) n = imageLayer ℓ n₀ n := by
    have : Finite (T (A := A) ℓ n) := finite_T ℓ n
    have : Finite (imageLayer (A := A) ℓ n₀ n) :=
      finite_of_le (show imageLayer (A := A) ℓ n₀ n ≤ T ℓ n from inf_le_right)
    exact AddSubgroup.eq_of_le_of_card_ge (inf_le_inf_right _ hsub) (by
      rw [hcard n n₀ le_rfl, hcard n (n₀ + 1) (Nat.le_succ n₀)])
  refine ⟨?_, ?_⟩
  · intro x hx
    obtain ⟨n, hn⟩ := AddCommGroup.mem_primaryComponent.mp (Hs_le_Pr ℓ n₀ hx)
    have hx' : x ∈ imageLayer (A := A) ℓ (n₀ + 1) n := by
      rw [hstable]
      exact ⟨hx, mem_tor.mpr hn⟩
    obtain ⟨y, hy, hyx⟩ := (mem_Hs ℓ).mp hx'.1
    exact ⟨ℓ ^ n₀ • y, (mem_Hs ℓ).mpr ⟨y, hy, rfl⟩, by
      rwa [← mul_nsmul', ← pow_succ']⟩
  · simpa only [imageLayer, T, pow_one] using imageLayer_one (A := A) ℓ n₀

omit hℓ in
theorem finite_quotient {n₀ : ℕ} (hn₀ : ∀ n, n₀ ≤ n → I (A := A) ℓ n = I ℓ n₀) :
    Finite (Pr (A := A) ℓ ⧸ (Hs (A := A) ℓ n₀).addSubgroupOf (Pr (A := A) ℓ)) := by
  let P := Pr (A := A) ℓ
  let N := (Hs (A := A) ℓ n₀).addSubgroupOf P
  let Q := P ⧸ N
  let π : P →+ Q := QuotientAddGroup.mk' N
  have hπ : Function.Surjective π := QuotientAddGroup.mk'_surjective N
  obtain ⟨hdiv, -⟩ := Hs_props ℓ hn₀
  have hπzero (x : P) : π x = 0 ↔ (x : A) ∈ Hs (A := A) ℓ n₀ := by
    change x ∈ (QuotientAddGroup.mk' N).ker ↔ (x : A) ∈ Hs (A := A) ℓ n₀
    rw [QuotientAddGroup.ker_mk', AddSubgroup.mem_addSubgroupOf]
  have hπdiv (x : P) (hx : π x = 0) : ∃ y : P, π y = 0 ∧ ℓ • y = x := by
    obtain ⟨y, hy, hyx⟩ := hdiv x ((hπzero x).mp hx)
    let yP : P := ⟨y, Hs_le_Pr ℓ n₀ hy⟩
    exact ⟨yP, (hπzero yP).mpr hy, Subtype.ext hyx⟩
  have hKP : tor A ℓ ≤ P := fun x hx ↦ AddCommGroup.mem_primaryComponent.mpr
    ⟨1, by simpa only [pow_one] using mem_tor.mp hx⟩
  have : Finite (tor P ℓ) := by
    rw [tor_addSubgroupOf P ℓ]
    exact Finite.of_equiv _ (AddSubgroup.addSubgroupOfEquivOfLe hKP).toEquiv.symm
  have hmap : (tor P ℓ).map π = tor Q ℓ := by
    ext q
    rw [mem_map, mem_tor]
    constructor
    · rintro ⟨x, hx, rfl⟩
      rw [← map_nsmul, mem_tor.mp hx, map_zero]
    · intro hq
      obtain ⟨x, rfl⟩ := hπ q
      have hx : π (ℓ • x) = 0 := (map_nsmul π ℓ x).trans hq
      obtain ⟨y, hy, hyx⟩ := hπdiv (ℓ • x) hx
      exact ⟨x - y, mem_tor.mpr (by rw [smul_sub, hyx, sub_self]),
        by rw [map_sub, hy, sub_zero]⟩
  have : Finite (tor Q ℓ) := by
    rw [← hmap, ← AddMonoidHom.domRestrict_range (tor P ℓ) π]
    exact Finite.of_surjective _ (π.domRestrict (tor P ℓ)).rangeRestrict_surjective
  have hkill (q : Q) : ℓ ^ n₀ • q = 0 := by
    obtain ⟨x, rfl⟩ := hπ q
    rw [← map_nsmul, hπzero]
    exact (mem_Hs ℓ).mpr ⟨x, x.property, rfl⟩
  have : Finite (T (A := Q) ℓ n₀) := finite_T ℓ n₀
  exact Finite.of_surjective (T (A := Q) ℓ n₀).subtype fun q ↦ ⟨⟨q, mem_tor.mpr (hkill q)⟩, rfl⟩

end Assembly

section Main

variable {A : Type*} [AddCommGroup A] (ℓ : ℕ) [hℓ : Fact ℓ.Prime]

theorem main [Finite (tor A ℓ)] (r : ℕ) (τ : A →+ A)
    (hle : Nat.card (tor A ℓ) ≤ ℓ ^ r)
    (hτ : ∀ x : A, ℓ ^ 2 • x = 0 → τ x = x)
    (c k₀ : ℕ) (hfix : ∀ k : ℕ,
      Nat.card {x : A // x ∈ AddCommGroup.primaryComponent A ℓ ∧ (⇑τ)^[ℓ ^ (k₀ + k)] x = x} =
        ℓ ^ (r * k + c)) (n : ℕ) :
    Nat.card (T (A := A) ℓ n) = ℓ ^ (r * n) := by
  let t : AddMonoid.End A := τ
  let Fix (k : ℕ) := Pr (A := A) ℓ ⊓ eker (t ^ ℓ ^ (k₀ + k) - 1)
  have hcard (k : ℕ) : Nat.card (Fix k) = ℓ ^ (r * k + c) := by
    refine (Nat.card_congr (Equiv.subtypeEquivRight fun x ↦ ?_)).trans (hfix k)
    change (x ∈ Pr (A := A) ℓ ∧ x ∈ eker (t ^ ℓ ^ (k₀ + k) - 1)) ↔ _
    rw [mem_eker_sub_one]
    rfl
  have hbound (k : ℕ) : Fix k ≤ T (A := A) ℓ (c + k) := by
    induction k with
    | zero =>
      intro x hx
      have hF : Nat.card (Fix 0) = ℓ ^ c := by simpa only [mul_zero, zero_add] using hcard 0
      have : Finite (Fix 0) :=
        Nat.finite_of_card_ne_zero (by rw [hF]; exact pow_ne_zero c hℓ.out.ne_zero)
      have hx' : Nat.card (Fix 0) • (⟨x, hx⟩ : Fix 0) = 0 := card_nsmul_eq_zero'
      rw [hF] at hx'
      exact mem_tor.mpr (congrArg Subtype.val hx')
    | succ k ih =>
      intro x hx
      let σ := t ^ ℓ ^ (k₀ + k)
      let N : AddMonoid.End A := ∑ j ∈ Finset.range ℓ, σ ^ j
      have hσ (a : A) (ha : ℓ ^ 2 • a = 0) : σ a = a := iterate_fixed (hτ a ha) _
      have hxfix : (σ ^ ℓ) x = x := by
        have h := (mem_eker_sub_one _).mp hx.2
        change ((t ^ ℓ ^ (k₀ + k)) ^ ℓ) x = x
        rwa [← pow_mul, ← pow_succ]
      have hNxfix : σ (N x) = N x := by
        have hg : (σ - 1) * N = σ ^ ℓ - 1 := mul_geom_sum σ ℓ
        have hn := DFunLike.congr_fun hg x
        change σ (N x) - N x = (σ ^ ℓ) x - x at hn
        rw [hxfix, sub_self] at hn
        exact sub_eq_zero.mp hn
      have hNx : N x ∈ Fix k := ⟨map_mem_Pr ℓ N hx.1, (mem_eker_sub_one _).mpr hNxfix⟩
      have hk : ℓ ^ (c + k) • N x = 0 := mem_tor.mp (ih hNx)
      rw [← map_nsmul] at hk
      have hp := map_mem_Pr ℓ (nsmulAddMonoidHom (ℓ ^ (c + k))) hx.1
      have hz := (norm_annihilates_iff ℓ σ hσ (ℓ ^ (c + k) • x)
        (AddCommGroup.mem_primaryComponent.mp hp)).mp hk
      exact mem_tor.mpr (by rw [← mul_smul, ← pow_succ'] at hz; exact hz)
  have htail (j d : ℕ) :
      Nat.card (T (A := A) ℓ (j + d)) ≤ Nat.card (T (A := A) ℓ j) *
        Nat.card (I (A := A) ℓ j) ^ d := by
    induction d with
    | zero => rw [Nat.add_zero, pow_zero, mul_one]
    | succ d ih =>
      have : Finite (I (A := A) ℓ j) := finite_I ℓ j
      have hj := AddSubgroup.card_le_of_le (I_antitone (A := A) ℓ (Nat.le_add_right j d))
      rw [← Nat.add_assoc, card_T_succ, pow_succ, ← mul_assoc, mul_comm _ (Nat.card (I ℓ j))]
      exact Nat.mul_le_mul hj ih
  have hI (j : ℕ) : Nat.card (I (A := A) ℓ j) = ℓ ^ r := by
    refine le_antisymm ((card_I_le ℓ j).trans hle) ?_
    apply le_of_forall_mul_pow_le (D := ℓ ^ (r * j + c))
      (C := Nat.card (T (A := A) ℓ j) * Nat.card (I (A := A) ℓ j) ^ c)
      (pow_pos hℓ.out.pos _)
    intro d
    have : Finite (T (A := A) ℓ (c + (j + d))) := finite_T ℓ _
    calc
      _ = Nat.card (Fix (j + d)) := by rw [hcard, ← pow_mul, ← pow_add]; congr 1; ring
      _ ≤ Nat.card (T (A := A) ℓ (c + (j + d))) := AddSubgroup.card_le_of_le (hbound _)
      _ = Nat.card (T (A := A) ℓ (j + (c + d))) := by rw [Nat.add_left_comm]
      _ ≤ Nat.card (T (A := A) ℓ j) * Nat.card (I (A := A) ℓ j) ^ (c + d) := htail j (c + d)
      _ = _ := by rw [pow_add, mul_assoc]
  induction n with
  | zero => rw [T_zero, card_bot, mul_zero, pow_zero]
  | succ n ih => rw [card_T_succ, hI, ih, Nat.mul_succ, pow_add, mul_comm]

end Main

end P2mTorsionGrowth

open P2mTorsionGrowth in
theorem _root_.AddCommGroup.natCard_torsionBy_pow_eq_pow_of_natCard_fixed_primaryComponent
    {A : Type*} [AddCommGroup A] (ℓ : ℕ) [Fact ℓ.Prime] (r : ℕ) (τ : A →+ A)
    (hfin : Finite (Submodule.torsionBy ℤ A (ℓ : ℤ)))
    (hle : Nat.card (Submodule.torsionBy ℤ A (ℓ : ℤ)) ≤ ℓ ^ r)
    (hτ : ∀ x : A, ℓ ^ 2 • x = 0 → τ x = x)
    (hfix : ∃ c k₀ : ℕ, ∀ k : ℕ,
      Nat.card {x : A // x ∈ AddCommGroup.primaryComponent A ℓ ∧ (⇑τ)^[ℓ ^ (k₀ + k)] x = x} =
        ℓ ^ (r * k + c))
    (n : ℕ) :
    Nat.card (Submodule.torsionBy ℤ A ((ℓ ^ n : ℕ) : ℤ)) = ℓ ^ (r * n) := by
  obtain ⟨c, k₀, hfix⟩ := hfix
  have : Finite (tor A ℓ) := hfin
  exact main ℓ r τ hle hτ c k₀ hfix n

end AddCommGroup_natCard_torsionBy_pow_eq_pow_of_natCard_fixed_primaryComponent
end AlgebraicCurves.Foundations.Algebra.Proofs
end ProofImplementation
