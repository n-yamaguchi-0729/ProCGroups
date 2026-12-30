/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.DirectSystems.PruferRoots
public import Nyll.ProCGroups.DirectSystems.EquivalenceClasses

/-!
# The Prüfer group as a direct limit of cyclic groups

Ribes–Zalesskii, Example 1.2.5(3). The transition from `ℤ/pⁿℤ` to
`ℤ/pᵐℤ` sends the class of `a` to that of `a * p^(m-n)`. It is the natural
inclusion when both groups are viewed as roots of unity.
-/

@[expose] public section

noncomputable section

namespace ProCGroups.DirectSystems

open Duality

variable (p : ℕ) [Fact p.Prime]

/-- Canonical inclusion of a finite cyclic group in the Prüfer group. -/
def pruferStage (n : ℕ) :
    ZMod (p ^ n) →+ Additive (CommGroup.primaryComponent RationalCircle p) :=
  (pruferLevels p n).subtype.comp (pruferLevelEquiv p n).toAddMonoidHom

theorem pruferStage_injective (n : ℕ) : Function.Injective (pruferStage p n) :=
  (pruferLevels p n).subtype_injective.comp (pruferLevelEquiv p n).injective

/-- The class of one maps to the standard primitive root of unity. -/
theorem pruferStage_value (n : ℕ) (x : ZMod (p ^ n)) :
    rationalInclusion (pruferStage p n x).toMul.val = ZMod.toCircle x := by
  let e := AddEquiv.ofBijective (pruferRootMap p n) (bijective_pruferRootMap p n)
  have he : e (pruferLevelEquiv p n x) =
      (ZMod.rootsOfUnityAddChar (p ^ n)).toAddMonoidHom x := e.apply_symm_apply _
  exact congrArg (fun a : Additive (rootsOfUnity (p ^ n) Circle) ↦
    (a.toMul.val : Circle)) he

/-- Natural injections between the finite cyclic groups. -/
def pruferTransition (n m : ℕ) (h : n ≤ m) : ZMod (p ^ n) →+ ZMod (p ^ m) :=
  (pruferLevelEquiv p m).symm.toAddMonoidHom.comp
    ((inclusion (pruferLevels p) n m h).comp (pruferLevelEquiv p n).toAddMonoidHom)

theorem pruferStage_transition (n m : ℕ) (h : n ≤ m) (x : ZMod (p ^ n)) :
    pruferStage p m (pruferTransition p n m h x) = pruferStage p n x := by
  let y := inclusion (pruferLevels p) n m h (pruferLevelEquiv p n x)
  exact congrArg (pruferLevels p m).subtype ((pruferLevelEquiv p m).apply_symm_apply y)

instance : DirectedSystem (fun n ↦ ZMod (p ^ n)) (pruferTransition p · · ·) where
  map_self i x := pruferStage_injective p i (pruferStage_transition p i i le_rfl x)
  map_map k j i hij hjk x := by
    apply pruferStage_injective p k
    rw [pruferStage_transition, pruferStage_transition, pruferStage_transition]

theorem pruferTransition_injective (n m : ℕ) (h : n ≤ m) :
    Function.Injective (pruferTransition p n m h) := by
  intro x y he
  apply pruferStage_injective p n
  rw [← pruferStage_transition p n m h x, he, pruferStage_transition]

/-- The formula in residue class coordinates. -/
theorem pruferTransition_natCast (n m : ℕ) (h : n ≤ m) (a : ℕ) :
    pruferTransition p n m h (a : ZMod (p ^ n)) = ((a * p ^ (m - n) : ℕ) : ZMod (p ^ m)) := by
  apply ZMod.injective_toCircle
  rw [← pruferStage_value, pruferStage_transition, pruferStage_value]
  apply Subtype.ext
  have hp : (↑(p ^ (m - n) : ℕ) : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (pow_ne_zero _ (Fact.out : p.Prime).ne_zero)
  rw [ZMod.toCircle_natCast, ZMod.toCircle_natCast,
    show p ^ m = p ^ n * p ^ (m - n) from by rw [← pow_add, Nat.add_sub_of_le h],
    Nat.cast_mul, Nat.cast_mul, ← mul_assoc, mul_div_mul_right _ _ hp]

/-- The Prüfer group is the direct limit of the cyclic p-groups with
their natural injections. -/
theorem isDirectLimit_prufer : IsDirectLimit (pruferTransition p) (pruferStage p) := by
  apply isDirectLimit_of_representatives _ _ (pruferStage_transition p)
  · intro x
    obtain ⟨n, hn⟩ := CommGroup.mem_primaryComponent.mp x.toMul.property
    let y : pruferLevels p n := ⟨x, (Subtype.ext hn : x.toMul ^ p ^ n = 1)⟩
    exact ⟨n, (pruferLevelEquiv p n).symm y,
      congrArg (pruferLevels p n).subtype ((pruferLevelEquiv p n).apply_symm_apply y)⟩
  · intro n x hx
    refine ⟨n, le_rfl, ?_⟩
    rw [DirectedSystem.map_self' (pruferTransition p)]
    exact (injective_iff_map_eq_zero _).mp (pruferStage_injective p n) _ hx

/-- In the quotient-of-representatives model, the comparison with the
Prüfer group sends each class to its corresponding root of unity. -/
def pruferEquiv : DirectLimit (fun n ↦ ZMod (p ^ n)) (pruferTransition p) ≃+
    Additive (CommGroup.primaryComponent RationalCircle p) :=
  Classical.choose ((isDirectLimit_classMap (pruferTransition p)).existsUnique_equiv
    (isDirectLimit_prufer p)).exists

theorem pruferEquiv_mk (n : ℕ) (x : ZMod (p ^ n)) :
    pruferEquiv p ⟦⟨n, x⟩⟧ = pruferStage p n x :=
  DFunLike.congr_fun (Classical.choose_spec
    ((isDirectLimit_classMap (pruferTransition p)).existsUnique_equiv
      (isDirectLimit_prufer p)).exists n) x

end ProCGroups.DirectSystems
