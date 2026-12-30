/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.Abelian.PrimaryBoundaryRelations
public import Nyll.ProCGroups.Abelian.PrimaryDetection
public import Nyll.ProCGroups.Abelian.PrimeToPowerQuotient
public import Mathlib.Data.Nat.Factorization.Basic

/-! # Finiteness of abelian power quotients by primary detection -/

@[expose] public section

noncomputable section

open ProCGroups ProCGroups.ProC

namespace ProCGroups.Abelian

private abbrev primary (p : ℕ) [Fact p.Prime] (A : Type*) [CommGroup A] [TopologicalSpace A]
    [IsTopologicalGroup A] :=
  A ⧸ proCResidualCore (FiniteGroupClass.pGroup p) A

private abbrev powerQuotient (n : ℕ) (A : Type*) [CommGroup A] :=
  A ⧸ (powMonoidHom (α := A) n).range

/-- The quotient by the actual power subgroup is finite if its finitely many
relevant prime-primary power quotients are finite. -/
theorem finite_powerQuotient_of_primary
    (A : Type*) [CommGroup A] [TopologicalSpace A] [IsTopologicalGroup A]
    [CompactSpace A] [T2Space A] [TotallyDisconnectedSpace A]
    (n : ℕ) (hn : n ≠ 0)
    (hfin : ∀ p [Fact p.Prime], p ∣ n →
      let P := A ⧸ proCResidualCore (FiniteGroupClass.pGroup p) A
      Finite (P ⧸ (powMonoidHom (α := P) n).range)) :
    Finite (A ⧸ (powMonoidHom (α := A) n).range) := by
  let N := (powMonoidHom (α := A) n).range
  let B := powerQuotient n A
  let : IsClosed (N : Set A) := isClosed_powMonoidHom_range_of_compact A n
  let : T2Space B := QuotientGroup.instT2Space (H := N)
  let : TotallyDisconnectedSpace B := totallyDisconnectedSpace_quotient_closedNormal N inferInstance
  let q : A →ₜ* B := ContinuousMonoidHom.quotientMk N
  have hkill (b : B) : b ^ n = 1 := by
    obtain ⟨a, rfl⟩ := QuotientGroup.mk'_surjective N b
    rw [← map_pow]
    exact (QuotientGroup.eq_one_iff _).mpr ⟨a, rfl⟩
  let Q (p : ℕ) [Fact p.Prime] := (powMonoidHom (α := primary p A) n).range
  let f (p : ℕ) [Fact p.Prime] : B →* powerQuotient n (primary p A) :=
    QuotientGroup.map N (Q p) (QuotientGroup.mk' _) (by
      rintro _ ⟨x, rfl⟩
      exact ⟨QuotientGroup.mk' _ x, (map_pow (QuotientGroup.mk' _) x n).symm⟩)
  let S := {p // p ∈ n.primeFactors}
  let : ∀ p : S, Fact p.val.Prime := fun p => ⟨(Nat.mem_primeFactors.mp p.property).1⟩
  let g : B →* (∀ p : S, powerQuotient n (primary p.val A)) :=
    MonoidHom.pi (fun p => f p.val)
  let : ∀ p : S, Finite (powerQuotient n (primary p.val A)) :=
    fun p => hfin p.val (Nat.mem_primeFactors.mp p.property).2.1
  apply Finite.of_injective g
  apply (injective_iff_map_eq_one g).mpr
  intro b hb
  apply eq_one_of_forall_primaryQuotient b
  intro p hprime
  have hp : p.Prime := hprime.out
  let π : B →* primary p B := QuotientGroup.mk' _
  have he (z : primary p B) : z ^ n = 1 := by
    obtain ⟨x, rfl⟩ := QuotientGroup.mk'_surjective _ z
    exact (map_pow π x n).symm.trans ((congrArg π (hkill x)).trans π.map_one)
  by_cases hdiv : p ∣ n
  · have hmem : p ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨hp, hdiv, hn⟩
    obtain ⟨a, rfl⟩ := QuotientGroup.mk'_surjective N b
    have hcoord : f p (q a) = 1 := congrFun hb ⟨p, hmem⟩
    obtain ⟨y, hy⟩ := (QuotientGroup.eq_one_iff _).mp hcoord
    let v := primaryQuotientMap p q
    calc
      π (q a) = v (QuotientGroup.mk' _ a) := (primaryQuotientMap_apply_mk p q a).symm
      _ = v (y ^ n) := congrArg v hy.symm
      _ = (v y) ^ n := map_pow v y n
      _ = 1 := he (v y)
  · have hP : HasOpenNormalBasisInClass (FiniteGroupClass.pGroup p) (primary p B) :=
      proCResidualCoreQuotient_hasOpenNormalBasisInClass (FiniteGroupClass.pGroup_formation p)
    let M := proCResidualCore (FiniteGroupClass.pGroup p) B
    let : IsClosed (M : Set B) := proCResidualCore_isClosed (FiniteGroupClass.pGroup p) B
    let : T2Space (primary p B) := QuotientGroup.instT2Space (H := M)
    let : TotallyDisconnectedSpace (primary p B) :=
      totallyDisconnectedSpace_quotient_closedNormal M inferInstance
    obtain ⟨x, hx⟩ := hP.pow_surjective_of_prime_not_dvd hdiv (π b)
    exact hx.symm.trans (he x)

end ProCGroups.Abelian
