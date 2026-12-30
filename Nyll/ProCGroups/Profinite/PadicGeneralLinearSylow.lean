/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.FiniteGroups.GeneralLinearSylow
public import Nyll.ProCGroups.ProC.GroupPredicates.PadicGeneralLinear
public import Nyll.ProCGroups.Order.IndexFromProjections
public import Nyll.ProCGroups.Profinite.Sylow

/-!
# Sylow subgroups of GL over the p-adic integers

All positive precisions give the same Sylow index. The separating
family of reductions then computes the index before reduction.
-/

@[expose] public section

namespace ProCGroups.GeneralLinear

open Matrix Supernatural

variable (n : Type*) [DecidableEq n] [Fintype n] (p : ℕ) [Fact p.Prime]

/-- **Ribes–Zalesskii, Exercise 2.3.12(d).** Every p-Sylow subgroup of
GL over the p-adic integers is open, with the indicated index. -/
theorem index_padic_sylow {P : Subgroup (GL n ℤ_[p])} (h : IsProfiniteSylow p P) :
    IsOpen (P : Set (GL n ℤ_[p])) ∧
      P.index = ∏ i : Fin (Fintype.card n), (p ^ (i.val + 1) - 1) := by
  let f := fun i : ℕ ↦ padicReduction n p (i + 1)
  have hs (i : ℕ) : Function.Surjective (f i) := padicReduction_surjective n p _
  have hd : Antitone (fun i ↦ (f i).toMonoidHom.ker) :=
    fun _ _ h ↦ ker_padicReduction_antitone n p (Nat.succ_le_succ h)
  have he (x : GL n ℤ_[p]) (hx : ∀ i, f i x = 1) : x = 1 := by
    apply eq_one_of_forall_padicReduction n p
    intro i
    exact ker_padicReduction_antitone n p (Nat.le_succ i)
      (show x ∈ (f i).toMonoidHom.ker from hx i)
  apply index_eq_of_constant_quotients f hs hd.directed_ge he h.isClosed
  intro i
  obtain ⟨S, hS⟩ := isFiniteHall_singleton_iff.mp (h.finite_image _ (hs i))
  rw [← hS]
  exact index_sylow n p (Nat.succ_ne_zero i) S

/-- In particular the p-adic general linear group has a Sylow subgroup
of this finite supernatural index. -/
theorem exists_padic_sylow :
    ∃ P : Subgroup (GL n ℤ_[p]), IsProfiniteSylow p P ∧
      supernaturalIndex P =
        ofNat (∏ i : Fin (Fintype.card n), (p ^ (i.val + 1) - 1)) := by
  obtain ⟨P, hP⟩ := exists_profiniteSylow (GL n ℤ_[p]) p
  obtain ⟨ho, hi⟩ := index_padic_sylow n p hP
  exact ⟨P, hP, (supernaturalIndex_of_isOpen ho).trans (congrArg ofNat hi)⟩

end ProCGroups.GeneralLinear
