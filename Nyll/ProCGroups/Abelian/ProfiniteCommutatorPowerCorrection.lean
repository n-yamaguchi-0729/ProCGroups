/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.Generation.ProcyclicProfinitePowers
public import Nyll.ProCGroups.Abelian.ConjugationDifferenceIntersection
public import Mathlib.GroupTheory.Commutator.Basic
public import Mathlib.Tactic.Group

/-! # Correcting the commutator of a profinite unit power -/

public section

noncomputable section

namespace ProCGroups.Completion

private abbrev integerStagesClass : FiniteGroupClass.{0} := FiniteGroupClass.allFinite

/-- The natural numbers are dense in the completed integers. -/
theorem denseRange_natCast_profiniteInteger : DenseRange (Nat.cast : ℕ → ProfiniteInteger) := by
  let : Nonempty (ProCIntegerIndex integerStagesClass) :=
    ⟨ProCIntegerIndex.ofAllFiniteModulus 1 Nat.zero_lt_one⟩
  let S := proCIntegerSystem integerStagesClass
  let ρ : ∀ i : ProCIntegerIndex integerStagesClass, ℕ → S.X i := fun i n => (n : ZMod i.modulus)
  have hρ : S.CompatibleMaps ρ := by
    intro i j hij
    funext n
    exact map_natCast (ZMod.castHom hij (ZMod i.modulus)) n
  have hsurj (i : ProCIntegerIndex integerStagesClass) : Function.Surjective (ρ i) := by
    let : NeZero i.modulus := ⟨i.positive.ne'⟩
    exact ZMod.natCast_zmod_surjective
  have h := ProCGroups.InverseSystems.InverseSystem.denseRange_lift
    (S := S) ρ hρ hsurj directed_proCIntegerIndex_allFinite
  exact h

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G]

/-- A profinite unit power generates the same closed cyclic subgroup. -/
theorem closure_zpowers_profiniteUnitPower (g : G) (a : ProfiniteIntegerˣ) :
    (Subgroup.zpowers (profinitePowerHom g (Multiplicative.ofAdd (a :
      ProfiniteInteger)))).topologicalClosure = (Subgroup.zpowers g).topologicalClosure := by
  rw [← profinitePowerHom_range_eq_closure_zpowers, ← profinitePowerHom_range_eq_closure_zpowers]
  apply le_antisymm
  · rintro _ ⟨n, rfl⟩
    refine ⟨Multiplicative.ofAdd ((a : ProfiniteInteger) * n.toAdd), ?_⟩
    exact (profinitePowerHom_mul g (a : ProfiniteInteger) n.toAdd).symm
  · rintro _ ⟨n, rfl⟩
    refine ⟨Multiplicative.ofAdd ((↑a⁻¹ : ProfiniteInteger) * n.toAdd), ?_⟩
    change profinitePowerHom (profinitePowerHom g (Multiplicative.ofAdd (a : ProfiniteInteger)))
      (Multiplicative.ofAdd ((↑a⁻¹ : ProfiniteInteger) * n.toAdd)) = _
    rw [profinitePowerHom_mul, ← mul_assoc, Units.mul_inv, one_mul]
    rfl

end ProCGroups.Completion

namespace ProCGroups.Abelian

open ProCGroups.Completion
open scoped IsMulCommutative commutatorElement

universe u

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G]

local notation "D" => Subgroup.closedCommutator G

omit [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G] in
private theorem commutator_mem_closedCommutator' (x y : G) : ⁅x, y⁆ ∈ D :=
  Subgroup.commutator_le_closedCommutator G
    (Subgroup.commutator_mem_commutator (Subgroup.mem_top x) (Subgroup.mem_top y))

omit [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
  [TotallyDisconnectedSpace G] in
private theorem commute_of_mem_commutative_subgroup
    (N : Subgroup G) [IsMulCommutative N] {x y : G} (hx : x ∈ N) (hy : y ∈ N) :
    Commute x y := by
  exact congrArg Subtype.val (mul_comm (⟨x, hx⟩ : N) (⟨y, hy⟩ : N))

variable [IsMulCommutative (Subgroup.closedCommutator G)]

omit [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G] in
private theorem coe_conjugationDifference (x : G) (d : D) :
    ((conjugationDifference D x d : D) : G) = ⁅x, (d : G)⁆ := by
  change x * (d : G) * x⁻¹ / (d : G) = _
  rw [div_eq_mul_inv]
  rfl

omit [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G] in
/-- The displacement image consists of commutators with the closed commutator subgroup. -/
theorem mem_conjugationDifferenceImage_iff (x z : G) :
    z ∈ conjugationDifferenceImage D x ↔ ∃ d : D, ⁅x, (d : G)⁆ = z := by
  change (∃ d : D, ((conjugationDifference D x d : D) : G) = z) ↔ _
  simp only [coe_conjugationDifference]

omit [TotallyDisconnectedSpace G] in
/-- The conjugation displacement image of the closed commutator subgroup is closed. -/
theorem isClosed_conjugationDifferenceImage (x : G) :
    IsClosed (conjugationDifferenceImage D x : Set G) := by
  let : CompactSpace D := isCompact_iff_compactSpace.mp
    (Subgroup.isClosed_closedCommutator G).isCompact
  have h : (conjugationDifferenceImage D x : Set G) = Set.range (fun d : D => ⁅x, (d : G)⁆) :=
    Set.ext fun z => mem_conjugationDifferenceImage_iff x z
  rw [h]
  apply (isCompact_range ?_).isClosed
  change Continuous (fun d : D => x * (d : G) * x⁻¹ * (d : G)⁻¹)
  fun_prop

omit [IsMulCommutative (Subgroup.closedCommutator G)] in
private theorem profinitePowerHom_nat' (x : G) (n : ℕ) :
    profinitePowerHom x (Multiplicative.ofAdd (n : ProfiniteInteger)) = x ^ n := by
  simpa only [Int.cast_natCast, zpow_natCast] using profinitePowerHom_int x (n : ℤ)

private theorem conjugationDifferenceImage_profinitePower_le (x : G) (a : ProfiniteInteger) :
    conjugationDifferenceImage D (profinitePowerHom x (Multiplicative.ofAdd a)) ≤
      conjugationDifferenceImage D x := by
  intro z hz
  obtain ⟨d, rfl⟩ := (mem_conjugationDifferenceImage_iff _ _).mp hz
  let f (b : ProfiniteInteger) := ⁅profinitePowerHom x (Multiplicative.ofAdd b), (d : G)⁆
  have hf : Continuous f := by
    let p : ProfiniteInteger → G := fun b => profinitePowerHom x (Multiplicative.ofAdd b)
    have hp : Continuous p := (profinitePowerHom x).continuous.comp continuous_ofAdd
    change Continuous (fun b => p b * (d : G) * (p b)⁻¹ * (d : G)⁻¹)
    fun_prop
  have h : Set.range (Nat.cast : ℕ → ProfiniteInteger) ⊆
      f ⁻¹' (conjugationDifferenceImage D x : Set G) := by
    rintro _ ⟨n, rfl⟩
    change f (n : ProfiniteInteger) ∈ conjugationDifferenceImage D x
    have hv : f (n : ProfiniteInteger) ∈ conjugationDifferenceImage D (x ^ n) := by
      apply (mem_conjugationDifferenceImage_iff _ _).mpr
      refine ⟨d, ?_⟩
      unfold f
      rw [profinitePowerHom_nat']
    exact conjugationDifferenceImage_pow_le D x n hv
  exact closure_minimal h ((isClosed_conjugationDifferenceImage x).preimage hf)
    (denseRange_natCast_profiniteInteger a)

private theorem conjugationDifferenceImage_profinitePower_unit (x : G) (u : ProfiniteIntegerˣ) :
    conjugationDifferenceImage D
      (profinitePowerHom x (Multiplicative.ofAdd (u : ProfiniteInteger))) =
        conjugationDifferenceImage D x := by
  apply le_antisymm (conjugationDifferenceImage_profinitePower_le x u)
  have h := conjugationDifferenceImage_profinitePower_le
    (profinitePowerHom x (Multiplicative.ofAdd (u : ProfiniteInteger))) (↑u⁻¹ : ProfiniteInteger)
  rw [profinitePowerHom_mul, Units.mul_inv, profinitePowerHom_one] at h
  exact h

omit [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G] in
/-- Conjugation preserves each displacement subgroup in a metabelian group. -/
theorem conjugationDifferenceImage_conj_mem (x y : G) {z : G}
    (hz : z ∈ conjugationDifferenceImage D x) :
    y * z * y⁻¹ ∈ conjugationDifferenceImage D x := by
  obtain ⟨d, rfl⟩ := (mem_conjugationDifferenceImage_iff x z).mp hz
  let b : D := MulAut.conjNormal y d
  apply (mem_conjugationDifferenceImage_iff _ _).mpr
  refine ⟨b, ?_⟩
  have hyx : y * x * y⁻¹ = ⁅y, x⁆ * x := conj_eq_commutatorElement_mul
  have hb : Commute ⁅y, x⁆ (b : G) :=
    commute_of_mem_commutative_subgroup D (commutator_mem_closedCommutator' y x) b.property
  have hxb : Commute ⁅y, x⁆ ⁅x, (b : G)⁆ :=
    commute_of_mem_commutative_subgroup D (commutator_mem_closedCommutator' y x)
      (commutator_mem_closedCommutator' x b)
  rw [conjugate_commutatorElement, hyx]
  change ⁅x, (b : G)⁆ = ⁅⁅y, x⁆ * x, (b : G)⁆
  rw [commutatorElement_mul_left_eq_conj_mul, hb.commutator_eq, mul_one, hxb.eq,
    mul_inv_cancel_right]

omit [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G] in
private theorem commutator_natPow_div_mem_conjugationDifferenceImage (x y : G) (n : ℕ) :
    ⁅x ^ n, y⁆ * (⁅x, y⁆ ^ n)⁻¹ ∈ conjugationDifferenceImage D x := by
  induction n with
  | zero =>
    rw [pow_zero, commutatorElement_one_left, pow_zero, inv_one, mul_one]
    exact (conjugationDifferenceImage D x).one_mem
  | succ n ih =>
    have h₁ : ⁅x, ⁅x ^ n, y⁆⁆ ∈ conjugationDifferenceImage D x := by
      exact (mem_conjugationDifferenceImage_iff _ _).mpr
        ⟨⟨_, commutator_mem_closedCommutator' (x ^ n) y⟩, rfl⟩
    have h₂ := (conjugationDifferenceImage D x).mul_mem h₁ ih
    convert h₂ using 1
    rw [pow_succ' x n, commutatorElement_mul_left_eq_conj_mul, pow_succ]
    rw [commutatorElement_def (g₁ := x) (g₂ := ⁅x ^ n, y⁆)]
    group

private theorem commutator_profinitePow_div_mem_conjugationDifferenceImage
    (x y : G) (a : ProfiniteInteger) :
    ⁅profinitePowerHom x (Multiplicative.ofAdd a), y⁆ *
      (profinitePowerHom ⁅x, y⁆ (Multiplicative.ofAdd a))⁻¹ ∈ conjugationDifferenceImage D x := by
  let p (b : ProfiniteInteger) := profinitePowerHom x (Multiplicative.ofAdd b)
  let q (b : ProfiniteInteger) := profinitePowerHom ⁅x, y⁆ (Multiplicative.ofAdd b)
  let r (b : ProfiniteInteger) := ⁅p b, y⁆ * (q b)⁻¹
  have hr : Continuous r := by
    have hp : Continuous p := (profinitePowerHom x).continuous.comp continuous_ofAdd
    have hq : Continuous q := (profinitePowerHom ⁅x, y⁆).continuous.comp continuous_ofAdd
    change Continuous (fun b => p b * y * (p b)⁻¹ * y⁻¹ * (q b)⁻¹)
    fun_prop
  have h : Set.range (Nat.cast : ℕ → ProfiniteInteger) ⊆
      r ⁻¹' (conjugationDifferenceImage D x : Set G) := by
    rintro _ ⟨n, rfl⟩
    change r (n : ProfiniteInteger) ∈ conjugationDifferenceImage D x
    dsimp only [r, p, q]
    rw [profinitePowerHom_nat', profinitePowerHom_nat']
    exact commutator_natPow_div_mem_conjugationDifferenceImage x y n
  exact closure_minimal h ((isClosed_conjugationDifferenceImage x).preimage hr)
    (denseRange_natCast_profiniteInteger a)

/-- After replacing the first element by a profinite unit power, one can
adjust the second by an element of the closed commutator subgroup so the
commutator becomes exactly that unit power of the original commutator. -/
theorem exists_commutator_profiniteUnitPower_correction (x y : G) (u : ProfiniteIntegerˣ) :
    let x' := profinitePowerHom x (Multiplicative.ofAdd (u : ProfiniteInteger))
    ∃ d : D, ⁅x', y * (d : G)⁆ =
      profinitePowerHom ⁅x, y⁆ (Multiplicative.ofAdd (u : ProfiniteInteger)) := by
  intro x'
  let w := profinitePowerHom ⁅x, y⁆ (Multiplicative.ofAdd (u : ProfiniteInteger))
  have hw : w ∈ D := by
    let : CompactSpace D := isCompact_iff_compactSpace.mp
      (Subgroup.isClosed_closedCommutator G).isCompact
    let c : D := ⟨⁅x, y⁆, commutator_mem_closedCommutator' x y⟩
    let f : D →ₜ* G := ⟨(D).subtype, continuous_subtypeVal⟩
    have hm : f (profinitePowerHom c (Multiplicative.ofAdd (u : ProfiniteInteger))) ∈ D :=
      (profinitePowerHom c (Multiplicative.ofAdd (u : ProfiniteInteger))).property
    rw [map_profinitePowerHom] at hm
    exact hm
  have hcomm : Commute w ⁅x', y⁆ := commute_of_mem_commutative_subgroup D hw
    (commutator_mem_closedCommutator' x' y)
  have hz : ⁅x', y⁆⁻¹ * w ∈ conjugationDifferenceImage D x := by
    have h := (conjugationDifferenceImage D x).inv_mem
      (commutator_profinitePow_div_mem_conjugationDifferenceImage x y (u : ProfiniteInteger))
    change (⁅x', y⁆ * w⁻¹)⁻¹ ∈ _ at h
    rwa [mul_inv_rev, inv_inv, hcomm.inv_right.eq] at h
  have h := conjugationDifferenceImage_conj_mem x y⁻¹ hz
  rw [inv_inv, ← conjugationDifferenceImage_profinitePower_unit x u] at h
  obtain ⟨d, hd⟩ := (mem_conjugationDifferenceImage_iff _ _).mp h
  change ⁅x', (d : G)⁆ = y⁻¹ * (⁅x', y⁆⁻¹ * w) * y at hd
  refine ⟨d, ?_⟩
  rw [commutatorElement_mul_right_eq_mul_conj, hd]
  change ⁅x', y⁆ * y * (y⁻¹ * (⁅x', y⁆⁻¹ * w) * y) * y⁻¹ = w
  group

end ProCGroups.Abelian
