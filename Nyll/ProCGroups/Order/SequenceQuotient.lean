/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.Order.CompatibleSequences

/-!
# Identifying quotients of compatible sequences with integer rings

Any ring with separating reductions and a compatible interpretation of
sequences is isomorphic to the quotient of natural representatives.
This construction supplies normalized representatives and the formulas
for both positive and negative ordinary integers.
-/

@[expose] public section

namespace ProCGroups.ResidueSequences

universe u v

variable {ι : Type u} {d : ι → ℕ} [∀ i, NeZero (d i)]

/-- Least nonnegative representatives of a compatible family of residues. -/
def normalized (x : ∀ i, ZMod (d i))
    (hx : ∀ i j (h : d i ∣ d j), ZMod.castHom h (ZMod (d i)) (x j) = x i) :
    compatible d := by
  refine ⟨fun i ↦ (x i).val, ?_⟩
  intro i j h
  rw [← ZMod.natCast_eq_natCast_iff, ZMod.natCast_zmod_val,
    ← map_natCast (ZMod.castHom h (ZMod (d i))), ZMod.natCast_zmod_val, hx]

/-- Taking least representatives preserves all residues. -/
theorem project_normalized (x : ∀ i, ZMod (d i))
    (hx : ∀ i j (h : d i ∣ d j), ZMod.castHom h (ZMod (d i)) (x j) = x i) (i : ι) :
    project d i (normalized x hx) = x i :=
  ZMod.natCast_zmod_val _

/-- Natural representatives for a constant integer sequence.
This also handles negative integers. -/
def ofInt (d : ι → ℕ) [∀ i, NeZero (d i)] (z : ℤ) : compatible d :=
  normalized (fun i ↦ (z : ZMod (d i))) (fun _ _ _ ↦ map_intCast _ _)

variable {R : Type v} [CommRing R]
  (reduce : ∀ i, R →+* ZMod (d i))
  (hcomp : ∀ i j (h : d i ∣ d j) (x : R),
    ZMod.castHom h (ZMod (d i)) (reduce j x) = reduce i x)
  (hext : ∀ x y : R, (∀ i, reduce i x = reduce i y) → x = y)
  (value : compatible d →+* R)
  (hval : ∀ (a : compatible d) i, reduce i (value a) = project d i a)

include hext hval in
omit [∀ i, NeZero (d i)] in
/-- Equality in R agrees exactly with equivalence of sequences. -/
theorem congruence_eq_ker : congruence d = RingCon.ker value := by
  apply RingCon.ext
  intro a b
  rw [RingCon.ker_apply]
  constructor
  · intro h
    apply hext
    intro i
    rw [hval, hval]
    exact (ZMod.natCast_eq_natCast_iff _ _ _).mpr (h i)
  · intro h i
    apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
    exact (hval a i).symm.trans ((congrArg (reduce i) h).trans (hval b i))

include hcomp hext hval in
/-- Every element is represented by its sequence of nonnegative residues. -/
theorem value_surjective : Function.Surjective value := by
  intro x
  refine ⟨normalized (fun i ↦ reduce i x) (fun i j h ↦ hcomp i j h x), ?_⟩
  apply hext
  intro i
  rw [hval, project_normalized]

/-- The ring of values of compatible sequences is identified with the
quotient by termwise congruence. -/
noncomputable def quotientEquiv : (congruence d).Quotient ≃+* R :=
  let hk := congruence_eq_ker reduce hext value hval
  RingEquiv.ofBijective ((congruence d).lift value hk.le)
    (RingCon.lift_bijective_iff.mpr
      ⟨hk, value_surjective reduce hcomp hext value hval⟩)

/-- The coordinates of a class are its componentwise reductions. -/
theorem reduce_quotientEquiv_classOf (a : compatible d) (i : ι) :
    reduce i (quotientEquiv reduce hcomp hext value hval (classOf d a)) =
      (a.val i : ZMod (d i)) :=
  hval a i

/-- A constant natural sequence represents the corresponding natural number. -/
theorem quotientEquiv_constant (n : ℕ) :
    quotientEquiv reduce hcomp hext value hval (classOf d (constant d n)) = (n : R) := by
  apply hext
  intro i
  rw [reduce_quotientEquiv_classOf, map_natCast]
  rfl

/-- The least nonnegative representatives of a constant integer sequence
represent that integer, with either sign. -/
theorem quotientEquiv_ofInt (z : ℤ) :
    quotientEquiv reduce hcomp hext value hval (classOf d (ofInt d z)) = (z : R) := by
  apply hext
  intro i
  rw [reduce_quotientEquiv_classOf, map_intCast]
  exact ZMod.natCast_zmod_val _

end ProCGroups.ResidueSequences
