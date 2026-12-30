/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.FoxDifferential.Completed.Continuous.Topology
public import Nyll.ProCGroups.Completion.ProCIntegerPrimePower
public import Mathlib.Algebra.CharP.Basic
public import Mathlib.Algebra.CharP.Lemmas
public import Mathlib.RingTheory.Nilpotent.Lemmas
public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import Mathlib.Topology.Algebra.TopologicallyNilpotent

/-!
# Topological nilpotence of the actual completed group-algebra variables

In every finite coefficient and group quotient, `[g] - 1` is nilpotent. The inverse-limit
topology therefore makes its powers converge to zero. No power-series comparison or domain
property is assumed.
-/

@[expose] public section

noncomputable section

namespace FoxDifferential

universe u

variable (p : ℕ) [Fact (Nat.Prime p)]

/-- A p-power-order element is unipotent when p is nilpotent in a commutative ring. -/
theorem isNilpotent_sub_one_of_primePowerOrder
    {R : Type*} [CommRing R] (hp : IsNilpotent (p : R))
    (g : R) (n : ℕ) (hg : g ^ p ^ n = 1) : IsNilpotent (g - 1) := by
  rw [nilpotent_iff_mem_prime]
  intro J hJ
  let : J.IsPrime := hJ
  let q := Ideal.Quotient.mk J
  have hpzero : (p : R ⧸ J) = 0 := by
    have h := hp.map q
    rw [map_natCast] at h
    exact isNilpotent_iff_eq_zero.mp h
  let : CharP (R ⧸ J) p := (CharP.charP_iff_prime_eq_zero (Fact.out : Nat.Prime p)).mpr hpzero
  have hpow : (q g - 1) ^ p ^ n = 0 := by
    rw [sub_pow_char_pow, ← map_pow, hg, map_one, one_pow, sub_self]
  have hzero : q (g - 1) = 0 := by
    rw [map_sub, map_one]
    exact isNilpotent_iff_eq_zero.mp ⟨p ^ n, hpow⟩
  exact (Ideal.Quotient.eq_zero_iff_mem).mp hzero

/-- Each group-like difference is nilpotent in a finite p-primary abelian group algebra. -/
theorem isNilpotent_groupLike_sub_one_mod_primePower
    {Q : Type u} [CommGroup Q] (hQ : IsPGroup p Q)
    (m k : ℕ) (hm : m ∣ p ^ k) (g : Q) :
    IsNilpotent (MonoidAlgebra.of (ZMod m) Q g - 1) := by
  have hp : IsNilpotent (p : MonoidAlgebra (ZMod m) Q) := by
    refine ⟨k, ?_⟩
    have hz : (p : ZMod m) ^ k = 0 := by
      rw [← Nat.cast_pow, ZMod.natCast_eq_zero_iff]
      exact hm
    have h := congrArg (algebraMap (ZMod m) (MonoidAlgebra (ZMod m) Q)) hz
    rwa [map_pow, map_natCast, map_zero] at h
  obtain ⟨n, hn⟩ := hQ g
  apply isNilpotent_sub_one_of_primePowerOrder p hp _ n
  rw [← map_pow, hn, map_one]

/-- The variables `[g] - 1` of the actual completed abelian pro-p group algebra
are topologically nilpotent in its existing inverse-limit topology. -/
theorem zcGroupLike_sub_one_isTopologicallyNilpotent
    {H : Type u} [CommGroup H] [TopologicalSpace H] [IsTopologicalGroup H]
    (g : H) :
    IsTopologicallyNilpotent (zcGroupLike (ProCGroups.FiniteGroupClass.pGroup p) H g - 1) := by
  apply tendsto_subtype_rng.mpr
  apply tendsto_pi_nhds.mpr
  intro i
  change IsTopologicallyNilpotent
    (zcCompletedGroupAlgebraProjection (ProCGroups.FiniteGroupClass.pGroup p) H i
      (zcGroupLike (ProCGroups.FiniteGroupClass.pGroup p) H g - 1))
  apply IsNilpotent.isTopologicallyNilpotent
  change IsNilpotent
    (MonoidAlgebra.of (ZMod i.1.modulus)
      (H ⧸ ((OrderDual.ofDual i.2).val : Subgroup H))
      (QuotientGroup.mk' ((OrderDual.ofDual i.2).val : Subgroup H) g) - 1)
  obtain ⟨k, hk⟩ :=
    ProCGroups.Completion.ProCIntegerIndex.modulus_dvd_pow_of_mem_pGroup p i.1
  exact isNilpotent_groupLike_sub_one_mod_primePower p (OrderDual.ofDual i.2).property.2
    i.1.modulus k hk _

end FoxDifferential
