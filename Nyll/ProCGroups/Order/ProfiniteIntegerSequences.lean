/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.Order.SequenceQuotient
public import Nyll.ProCGroups.Completion.ProfinitePowers
public import Mathlib.Data.PNat.Basic

/-!
# The profinite integers as classes of natural sequences

Ribes–Zalesskii, Exercise 2.1.8(1). The positive integers index the
moduli. Ordinary integers give constant residues, interpreted by their
least nonnegative representatives when the integer is negative.
-/

@[expose] public section

namespace ProCGroups.ResidueSequences

open Completion

/-- The reduction of a profinite integer modulo a positive integer. -/
def reduceProfinite (i : ℕ+) : ProfiniteInteger →+* ZMod i.val :=
  proCIntegerProjRingHom _ (ProCIntegerIndex.ofAllFiniteModulus i.val i.property)

/-- The compatible residues of a profinite integer commute with restriction. -/
theorem reduceProfinite_transition (i j : ℕ+) (h : i.val ∣ j.val) (x : ProfiniteInteger) :
    ZMod.castHom h (ZMod i.val) (reduceProfinite j x) = reduceProfinite i x :=
  x.property (ProCIntegerIndex.ofAllFiniteModulus _ i.property)
    (ProCIntegerIndex.ofAllFiniteModulus _ j.property) h

/-- All positive integer residues determine a profinite integer. -/
theorem reduceProfinite_ext (x y : ProfiniteInteger)
    (h : ∀ i, reduceProfinite i x = reduceProfinite i y) : x = y :=
  ProCIntegerLimitCarrier.ext _ fun i ↦ h ⟨i.modulus, i.positive⟩

/-- The compatible sequence of residues determines a point of the original limit. -/
def profiniteValue : compatible PNat.val →+* ProfiniteInteger where
  toFun a := ⟨fun i ↦ project PNat.val ⟨i.modulus, i.positive⟩ a, fun i j h ↦
    project_transition PNat.val (i := ⟨i.modulus, i.positive⟩)
      (j := ⟨j.modulus, j.positive⟩) h a⟩
  map_zero' := ProCIntegerLimitCarrier.ext _ fun i ↦
    map_zero (project PNat.val ⟨i.modulus, i.positive⟩)
  map_one' := ProCIntegerLimitCarrier.ext _ fun i ↦
    map_one (project PNat.val ⟨i.modulus, i.positive⟩)
  map_add' a b := ProCIntegerLimitCarrier.ext _ fun i ↦
    map_add (project PNat.val ⟨i.modulus, i.positive⟩) a b
  map_mul' a b := ProCIntegerLimitCarrier.ext _ fun i ↦
    map_mul (project PNat.val ⟨i.modulus, i.positive⟩) a b

/-- The sequence quotient, with pointwise addition and multiplication,
gives the profinite integer ring. -/
noncomputable def profiniteEquiv :
    (congruence PNat.val).Quotient ≃+* ProfiniteInteger :=
  quotientEquiv reduceProfinite reduceProfinite_transition reduceProfinite_ext
    profiniteValue (fun _ _ ↦ rfl)

/-- A positive-modulus coordinate is the residue of the indexed entry. -/
theorem reduce_profiniteEquiv (a : compatible PNat.val) (i : ℕ+) :
    reduceProfinite i (profiniteEquiv (classOf _ a)) = (a.val i : ZMod i.val) :=
  rfl

/-- A nonnegative integer is represented by a literally constant sequence. -/
theorem profiniteEquiv_constant (n : ℕ) :
    profiniteEquiv (classOf _ (constant PNat.val n)) = (n : ProfiniteInteger) :=
  quotientEquiv_constant reduceProfinite reduceProfinite_transition reduceProfinite_ext
    profiniteValue (fun _ _ ↦ rfl) n

/-- All integers, including negative ones, have their constant reductions. -/
theorem profiniteEquiv_ofInt (z : ℤ) :
    profiniteEquiv (classOf _ (ofInt PNat.val z)) = (z : ProfiniteInteger) :=
  quotientEquiv_ofInt reduceProfinite reduceProfinite_transition reduceProfinite_ext
    profiniteValue (fun _ _ ↦ rfl) z

/-- Constant integer residues never identify two distinct integers. -/
theorem intCast_profinite_injective : Function.Injective (Int.cast : ℤ → ProfiniteInteger) := by
  intro a b hab
  let d := a - b
  let i : ℕ+ := ⟨d.natAbs + 1, Nat.succ_pos _⟩
  have h : (d : ZMod i.val) = 0 := by
    have hd : (d : ProfiniteInteger) = 0 := by rw [show d = a - b from rfl, Int.cast_sub, hab,
      sub_self]
    exact (map_intCast (reduceProfinite i) d).symm.trans
      ((congrArg (reduceProfinite i) hd).trans (map_zero _))
  exact sub_eq_zero.mp (Int.eq_zero_of_dvd_of_natAbs_lt_natAbs
    ((ZMod.intCast_zmod_eq_zero_iff_dvd d i.val).mp h)
    (by rw [Int.natAbs_natCast]; exact Nat.lt_succ_self _))

end ProCGroups.ResidueSequences
