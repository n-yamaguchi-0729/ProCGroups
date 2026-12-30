/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.CompletedGroupAlgebra.CyclicTrace
public import Nyll.ProCGroups.Completion.ProfinitePowers
public import Nyll.ProCGroups.FoxDifferential.Completed.ProCIntegerCoefficients.Core

/-! # A cyclic direction is regular in the full completed group algebra -/

@[expose] public section

noncomputable section

open CompletedGroupAlgebra
open ProCGroups ProCGroups.ProC ProCGroups.Completion

namespace FoxDifferential

universe u

local notation "ℛ" => FiniteGroupClass.allFinite

variable {G : Type u} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]

private def residueCharacter (n : ℕ) (hn : 0 < n)
    (χ : G →ₜ* Multiplicative ProfiniteInteger) : G →ₜ* Multiplicative (ZMod n) := by
  let i := ProCIntegerIndex.ofAllFiniteModulus n hn
  let f := proCIntegerProjRingHom (C := FiniteGroupClass.allFinite) i
  exact (show Multiplicative ProfiniteInteger →ₜ* Multiplicative (ZMod n) from
    { toMonoidHom := f.toAddMonoidHom.toMultiplicative
      continuous_toFun := continuous_ofAdd.comp
        ((continuous_proCIntegerProj (C := FiniteGroupClass.allFinite) i).comp continuous_toAdd) }
    ).comp χ

/-- A split cyclic direction can have any prescribed finite order divisor
after refining a specified finite quotient. -/
theorem exists_openNormal_refinement_dvd_orderOf_of_profiniteIntegerCharacter
    (a : G) (χ : G →ₜ* Multiplicative ProfiniteInteger)
    (ha : χ a = Multiplicative.ofAdd (1 : ProfiniteInteger))
    (U : OpenNormalSubgroupInClass ℛ G) (n : ℕ) (hn : 0 < n) :
    ∃ V : OpenNormalSubgroupInClass ℛ G, (V.val : Subgroup G) ≤ U.val ∧
      n ∣ orderOf (QuotientGroup.mk' (V.val : Subgroup G) a) := by
  let χₙ := residueCharacter n hn χ
  let W : OpenNormalSubgroup G := U.val ⊓ OpenNormalSubgroup.ker χₙ
  let V : OpenNormalSubgroupInClass ℛ G := ⟨W, openNormalSubgroup_finiteQuotient W⟩
  have hW : (W : Subgroup G) ≤ χₙ.toMonoidHom.ker := by
    intro x hx
    exact hx.2
  let f := QuotientGroup.lift (W : Subgroup G) χₙ.toMonoidHom hW
  let z := QuotientGroup.mk' (W : Subgroup G) a
  have hχ : f z = Multiplicative.ofAdd (1 : ZMod n) := by
    change χₙ a = _
    change Multiplicative.ofAdd
      (proCIntegerProjRingHom (C := FiniteGroupClass.allFinite)
        (ProCIntegerIndex.ofAllFiniteModulus n hn) (Multiplicative.toAdd (χ a))) = _
    rw [ha]
    exact congrArg Multiplicative.ofAdd (map_one _)
  have hd : orderOf (f z) ∣ orderOf z :=
    orderOf_dvd_of_pow_eq_one (by rw [← map_pow, pow_orderOf_eq_one, map_one])
  rw [hχ, orderOf_ofAdd_eq_addOrderOf, ZMod.addOrderOf_one] at hd
  refine ⟨V, ?_, hd⟩
  intro x hx
  exact hx.1

private theorem finite_cyclicDifference_trace
    {H K : Type u} [CommGroup H] [Group K] [Finite H]
    {n : ℕ} (f : H →* K) (a : H) (m : ℕ) (hm : 0 < m)
    (hfa : f (a ^ m) = 1) (hord : m * n ∣ orderOf a)
    (y : MonoidAlgebra (ModNCompletedCoeff n) H)
    (hy₀ : (MonoidAlgebra.of (ModNCompletedCoeff n) H a - 1) * y = 0) :
    MonoidAlgebra.mapDomainRingHom (ModNCompletedCoeff n) f y = 0 := by
  let R := ModNCompletedCoeff n
  have hma : m ∣ orderOf a := dvd_trans (dvd_mul_right m n) hord
  have hnc : n ∣ orderOf (a ^ m) := by
    obtain ⟨d, hd⟩ := hord
    rw [orderOf_pow_of_dvd hm.ne' hma, hd, mul_assoc, Nat.mul_div_cancel_left _ hm]
    exact dvd_mul_right n d
  have hy : MonoidAlgebra.of R H a * y = y := by
    rwa [sub_mul, one_mul, sub_eq_zero] at hy₀
  have hyPow (s : ℕ) : MonoidAlgebra.of R H (a ^ s) * y = y := by
    rw [map_pow]
    induction s with
    | zero => rw [pow_zero, one_mul]
    | succ s ih => rw [pow_succ', mul_assoc, ih, hy]
  have hz : (orderOf (a ^ m) : R) = 0 := by
    change (orderOf (a ^ m) : ZMod n) = 0
    exact (ZMod.natCast_eq_zero_iff _ _).mpr hnc
  exact MonoidAlgebra.mapDomainRingHom_eq_zero_of_leftInvariant (a ^ m) f hfa y (hyPow m) hz

private theorem cyclicDifference_stage_eq_zero
    (a : G) (χ : G →ₜ* Multiplicative ProfiniteInteger)
    (ha : χ a = Multiplicative.ofAdd (1 : ProfiniteInteger))
    (x : ZCCompletedGroupAlgebra ℛ G) (hx : (zcGroupLike ℛ G a - 1) * x = 0)
    (i : ProCIntegerIndex ℛ) (U : OpenNormalSubgroupInClass ℛ G) :
    zcCompletedGroupAlgebraProjection ℛ G (i, OrderDual.toDual U) x = 0 := by
  let Q := CompletedGroupAlgebraQuotientInClass G ℛ (OrderDual.toDual U)
  let : Finite Q := finite_completedGroupAlgebraQuotientInClass G ℛ (OrderDual.toDual U)
  let aU : Q := QuotientGroup.mk a
  let m := orderOf aU
  let n := i.modulus
  have hm : 0 < m := orderOf_pos aU
  obtain ⟨V, hUV, hV⟩ :=
    exists_openNormal_refinement_dvd_orderOf_of_profiniteIntegerCharacter
      a χ ha U (m * n) (Nat.mul_pos hm i.positive)
  let Q' := CompletedGroupAlgebraQuotientInClass G ℛ (OrderDual.toDual V)
  let : CommGroup Q' := inferInstanceAs (CommGroup (G ⧸ (V.val : Subgroup G)))
  let : Finite Q' := finite_completedGroupAlgebraQuotientInClass G ℛ (OrderDual.toDual V)
  let aV : Q' := QuotientGroup.mk a
  let f : Q' →* Q := OpenNormalSubgroupInClass.map (C := ℛ) (U := U) (V := V) hUV
  have hfc : f (aV ^ m) = 1 := by
    rw [map_pow]
    exact pow_orderOf_eq_one aU
  let y : MonoidAlgebra (ModNCompletedCoeff n) Q' :=
    zcCompletedGroupAlgebraProjection ℛ G (i, OrderDual.toDual V) x
  have hy : (MonoidAlgebra.of (ModNCompletedCoeff n) Q' aV - 1) * y = 0 :=
    zcCompletedGroupAlgebra_projection_sub_one_mul_eq_zero ℛ G a x
      (i, OrderDual.toDual V) hx
  have htrace : MonoidAlgebra.mapDomainRingHom (ModNCompletedCoeff n) f y = 0 :=
    finite_cyclicDifference_trace f aV m hm hfc hV y hy
  have hi :=
    zcCompletedGroupAlgebraTransition_projection ℛ G
      (i := (i, OrderDual.toDual U)) (j := (i, OrderDual.toDual V)) ⟨dvd_rfl, hUV⟩ x
  rw [zcCompletedGroupAlgebraTransition_sameCoeff ℛ G i hUV] at hi
  exact hi.symm.trans htrace

/-- If an element maps to the generator of a full profinite integer
direction, its group-like element minus one is a non-zero-divisor in
the full profinite completed group algebra. -/
theorem zcGroupLike_sub_one_mul_eq_zero_of_profiniteIntegerCharacter
    (a : G) (χ : G →ₜ* Multiplicative ProfiniteInteger)
    (ha : χ a = Multiplicative.ofAdd (1 : ProfiniteInteger))
    (x : ZCCompletedGroupAlgebra ℛ G) (hx : (zcGroupLike ℛ G a - 1) * x = 0) :
    x = 0 := by
  apply zcCompletedGroupAlgebraProjection_ext ℛ G
  rintro ⟨i, U⟩
  rw [zcCompletedGroupAlgebraProjection_zero]
  exact cyclicDifference_stage_eq_zero a χ ha x hx i (OrderDual.ofDual U)

end FoxDifferential
