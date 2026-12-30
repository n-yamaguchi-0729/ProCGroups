/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.Abelian.FullTateDivisionDisplacement
public import Mathlib.SetTheory.Cardinal.Finite

/-!
# Fixed sheets of a twisted division fibre

We label the quotient of the division fibre by the actual finite Tate
cokernel, starting from any one division point. On these labels, applying
Frobenius and then translating by −c gives a fixed sheet precisely when
the connecting class is c. This counts fixed sheets without requiring
injectivity of the map from the base to the point group.
-/

@[expose] public section

noncomputable section

namespace ProCGroups.FullTateModule

variable {M : Type*} [AddCommGroup M] (f : M →+ M)
variable (hdiv : ∀ m : ℕ, m ≠ 0 → Function.Surjective (fun x : M => m • x))

local notation "C" => FullTateModule M ⧸ AddMonoidHom.range (map f)

/-- The fibre of multiplication by m on points. -/
abbrev divisionFiber (m : ℕ+) (z : M) := {y : M // (m : ℕ) • y = z}

variable (m : ℕ+) (hm : ∀ c : FullTateModule M ⧸ (map f).range, (m : ℕ) • c = 0)
variable {z : M}

/-- The difference in the torsion group of two points above z. -/
def divisionDifference (x y : divisionFiber m z) : torsionLevel M m :=
  ⟨x.val - y.val, by
    change (m : ℕ) • (x.val - y.val) = 0
    rw [nsmul_sub, x.property, y.property, sub_self]⟩

/-- Sheet coordinates based at an arbitrary division point. -/
def divisionLabel (o y : divisionFiber m z) : C :=
  torsionCokernelMap f hdiv m hm (divisionDifference m y o)

/-- The sheets are exactly the orbits of the kernel of the torsion quotient. -/
theorem divisionLabel_sub (o x y : divisionFiber m z) :
    divisionLabel f hdiv m hm o x - divisionLabel f hdiv m hm o y =
      torsionCokernelMap f hdiv m hm (divisionDifference m x y) := by
  unfold divisionLabel
  rw [← map_sub]
  apply congrArg
  apply Subtype.ext
  exact sub_sub_sub_cancel_right x.val y.val o.val

/-- Every label occurs in the actual division fibre. -/
theorem divisionLabel_surjective (o : divisionFiber m z) :
    Function.Surjective (divisionLabel f hdiv m hm o) := by
  intro c
  obtain ⟨w, rfl⟩ := torsionCokernelMap_surjective f hdiv m hm c
  have h : (m : ℕ) • (w.val + o.val) = z := by
    rw [nsmul_add, o.property, show (m : ℕ) • w.val = 0 from w.property, zero_add]
  refine ⟨⟨_, h⟩, ?_⟩
  unfold divisionLabel
  apply congrArg
  exact Subtype.ext (add_sub_cancel_right w.val o.val)

variable [Finite f.ker] [∀ n : ℕ+, Finite (torsionLevel M n)]

/-- For f = Fⁿ − 1 the action on representatives is y ↦ Fⁿ(y) − w.
The resulting translation of labels is independent of the lift w of c. -/
theorem divisionLabel_twist {a : f.ker} (o y y' : divisionFiber m a.val) (w : torsionLevel M m)
    (hy : y'.val = y.val + f y.val - w.val) :
    divisionLabel f hdiv m hm o y' =
      divisionLabel f hdiv m hm o y +
        (connectingEquiv f hdiv a - torsionCokernelMap f hdiv m hm w) := by
  let v : torsionLevel M m := ⟨f y.val, by
    change (m : ℕ) • f y.val = 0
    rw [← map_nsmul, y.property]
    exact a.property⟩
  have hv : divisionDifference m y' y = v - w := by
    apply Subtype.ext
    change y'.val - y.val = f y.val - w.val
    rw [hy, add_sub_assoc, add_sub_cancel_left]
  rw [add_comm, ← sub_eq_iff_eq_add, divisionLabel_sub, hv, map_sub,
    torsionCokernelMap_division f hdiv m hm a y.val y.property v rfl]

/-- At the twist attached to z, fixed labelled sheets are equivalent to
a label and a point over z. -/
def fixedDivisionSheetsEquiv {P : Type*} (j : P → f.ker) (a : f.ker) :
    {s : C × P // s.1 + (connectingEquiv f hdiv (j s.2) - connectingEquiv f hdiv a) = s.1} ≃
      C × {p : P // j p = a} where
  toFun s := (s.val.1, ⟨s.val.2, by
    apply (connectingEquiv f hdiv).injective
    exact sub_eq_zero.mp (add_left_cancel (s.property.trans (add_zero _).symm))⟩)
  invFun s := ⟨(s.1, s.2.val), by
    change s.1 + (connectingEquiv f hdiv (j s.2.val) - connectingEquiv f hdiv a) = s.1
    rw [s.2.property, sub_self, add_zero]⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- The fibre count in the trace test, with the negative sign of the
twist and with no restriction on the properness of the base. -/
theorem card_fixedDivisionSheets {P : Type*} (j : P → f.ker) (a : f.ker) :
    Nat.card {s : C × P //
      s.1 + (connectingEquiv f hdiv (j s.2) - connectingEquiv f hdiv a) = s.1} =
      Nat.card C * Nat.card {p : P // j p = a} :=
  (Nat.card_congr (fixedDivisionSheetsEquiv f hdiv j a)).trans (Nat.card_prod _ _)

end ProCGroups.FullTateModule
