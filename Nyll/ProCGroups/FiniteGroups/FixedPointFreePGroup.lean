/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.FiniteGroups.FixedPointFreeNorm
public import Mathlib.GroupTheory.Sylow

/-!
# Fixed-point-free automorphisms of coprime prime-power order

For an action of a finite p-group on a nontrivial finite p'-group,
choose an invariant Sylow subgroup of the target. Its center is an
invariant nontrivial abelian group on which to apply the norm argument.
-/

@[expose] public section

namespace ProCGroups.FiniteGroups

open _root_.Subgroup
open scoped Pointwise

variable {P K : Type*} [Group P] [Group K] (ρ : P →* MulAut K)
  {p : ℕ} [hp : Fact p.Prime]

/-- Restrict a group action by automorphisms to an invariant subgroup. -/
def restrictAction (A : Subgroup K) (h : ∀ g, A.map (ρ g).toMonoidHom = A) :
    P →* MulAut A where
  toFun g := ((ρ g).subgroupMap A).trans (MulEquiv.subgroupCongr (h g))
  map_one' := by
    apply MulEquiv.ext
    intro x
    apply Subtype.ext
    change ρ 1 x.val = x.val
    rw [map_one, MulAut.one_apply]
  map_mul' g t := by
    apply MulEquiv.ext
    intro x
    apply Subtype.ext
    change ρ (g * t) x.val = ρ g (ρ t x.val)
    rw [map_mul, MulAut.mul_apply]

/-- A p-group acting on a finite p'-group preserves some q-Sylow
subgroup for each prime q. -/
theorem exists_invariant_sylow [Finite K] (hP : IsPGroup p P)
    (hk : ¬ p ∣ Nat.card K) (q : ℕ) [Fact q.Prime] :
    ∃ Q : Sylow q K, ∀ g, (Q : Subgroup K).map (ρ g).toMonoidHom = Q := by
  let := MulDistribMulAction.compHom K ρ
  let Q : Sylow q K := default
  obtain ⟨T, hT⟩ := hP.nonempty_fixed_point_of_prime_not_dvd_card (Sylow q K)
    (fun hd ↦ hk (hd.trans (Q.card_dvd_index.trans (Q : Subgroup K).index_dvd_card)))
  refine ⟨T, fun g ↦ ?_⟩
  have he : (↑(g • T) : Subgroup K) = T := congrArg Sylow.toSubgroup (hT g)
  rw [Sylow.pointwise_smul_def, Subgroup.pointwise_smul_def] at he
  exact he

/-- A p-group acting fixed-point-freely on a nontrivial finite p'-group
has no independent commuting pair of elements of order p. -/
theorem mem_zpowers_of_coprime_action [Finite K] [Nontrivial K] (hP : IsPGroup p P)
    (hk : ¬ p ∣ Nat.card K)
    (hf : ∀ a : P, a ≠ 1 → ∀ x : K, ρ a x = x → x = 1)
    {a b : P} (ha : a ^ p = 1) (hb : b ^ p = 1) (hne : b ≠ 1) (hc : Commute a b) :
    a ∈ zpowers b := by
  obtain ⟨q, hq, hd⟩ := Nat.exists_prime_and_dvd
    (show 1 < Nat.card K from Finite.one_lt_card).ne'
  have : Fact q.Prime := ⟨hq⟩
  obtain ⟨Q, hQ⟩ := exists_invariant_sylow ρ hP hk q
  let T : Subgroup K := Q
  have : Nontrivial T := T.nontrivial_iff_ne_bot.mpr (Q.ne_bot_of_dvd_card hd)
  have : Nontrivial (center T) := Q.isPGroup.center_nontrivial
  let : CommGroup (center T) :=
    { mul_comm := fun x y ↦ Subtype.ext (mem_center_iff.mp y.property x.val) }
  let φ := restrictAction ρ T hQ
  let ψ := restrictAction φ (center T) (fun g ↦
    characteristic_iff_map_eq.mp centerCharacteristic (φ g))
  refine mem_zpowers_of_fixedPointFree (A := center T) ψ ?_ ?_ ha hb hne hc
  · intro g hg x he
    exact Subtype.ext (Subtype.ext (hf g hg x.val.val (congrArg (fun t ↦ t.val.val) he)))
  · intro x hx
    rcases (Nat.dvd_prime hp.out).mp (orderOf_dvd_of_pow_eq_one hx) with h | h
    · exact orderOf_eq_one_iff.mp h
    · apply False.elim
      exact hk (h ▸ (orderOf_dvd_natCard x).trans
        ((center T).card_subgroup_dvd_card.trans T.card_subgroup_dvd_card))

end ProCGroups.FiniteGroups
