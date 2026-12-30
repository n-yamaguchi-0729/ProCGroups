/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.Algebra.CharP.Invertible
public import Nyll.ProCGroups.Abelian.AbelianModPower
public import Nyll.ProCGroups.ProC.MaximalQuotients.ResidualPowerDetection

/-! # Power quotients preserved by specialization -/

@[expose] public section

open ProCGroups.ProC

namespace ProCGroups.Abelian

/-- An integer invertible on the base is prime to the positive characteristic
of any of its residue fields. -/
theorem isSigmaNumber_compl_singleton_of_isUnit
    {R k : Type*} [CommRing R] [Field k] (f : R →+* k)
    {p n : ℕ} (hp : p.Prime) [CharP k p] (hn : IsUnit (n : R)) :
    FiniteGroupClass.IsSigmaNumber ({p}ᶜ : Set ℕ) n := by
  have hnk : IsUnit (n : k) := by simpa only [map_natCast] using hn.map f
  intro l _ hl hd
  have h : l = p := by simpa only [Set.mem_compl_iff, Set.mem_singleton_iff, not_not] using hl
  exact (CharP.isUnit_natCast_iff (R := k) hp).mp hnk (h ▸ hd)

variable {A B : Type*} [CommGroup A] [CommGroup B] [TopologicalSpace A] [TopologicalSpace B]
  [IsTopologicalGroup A] [CompactSpace A] [T2Space A]

/-- A surjection whose kernel vanishes in the pro-Sigma quotient induces a bijection
on the finite quotients modulo powers of a Sigma-number. -/
theorem bijective_quotientPowerMap_of_ker_le_residual
    (sigma : Set ℕ) (n : ℕ) (hn : FiniteGroupClass.IsSigmaNumber sigma n)
    [Finite (A ⧸ (powMonoidHom (α := A) n).range)]
    (f : A →ₜ* B) (hf : Function.Surjective f)
    (hker : f.ker ≤ proCResidualCore (FiniteGroupClass.sigmaGroup sigma) A) :
    let N := (powMonoidHom (α := A) n).range
    let M := (powMonoidHom (α := B) n).range
    let map := QuotientGroup.map N M f.toMonoidHom (fun _ ⟨y, hy⟩ =>
      ⟨f y, (map_pow f y n).symm.trans (congrArg f hy)⟩)
    Function.Bijective map := by
  intro N M map
  have : IsClosed (N : Set A) :=
    (isCompact_range (continuous_pow n : Continuous fun a : A => a ^ n)).isClosed
  let : T2Space (A ⧸ N) := QuotientGroup.instT2Space
  let q : A →ₜ* A ⧸ N := ⟨QuotientGroup.mk' N, QuotientGroup.continuous_mk⟩
  have hN : f.ker ≤ N := by
    intro a ha
    have hq := proCResidualCore_le_ker_of_finite_exponent sigma q n hn (fun x => by
      obtain ⟨b, rfl⟩ := QuotientGroup.mk'_surjective N x
      rw [← map_pow]
      exact (QuotientGroup.eq_one_iff (N := N) _).2 ⟨b, rfl⟩)
    exact (QuotientGroup.eq_one_iff (N := N) a).1 (hq (hker ha))
  have hpre : M.comap f.toMonoidHom ≤ N := by
    intro a ha
    obtain ⟨b, hb⟩ : ∃ b : B, b ^ n = f a := ha
    obtain ⟨c, rfl⟩ := hf b
    have hd : a / c ^ n ∈ f.ker := by
      change f (a / c ^ n) = 1
      rw [map_div, map_pow, hb, div_self']
    have h := N.mul_mem (hN hd) (show c ^ n ∈ N from ⟨c, rfl⟩)
    rwa [div_mul_cancel] at h
  refine ⟨?_, ?_⟩
  · apply (MonoidHom.ker_eq_bot_iff map).mp
    apply le_antisymm ?_ bot_le
    intro x hx
    obtain ⟨a, rfl⟩ := QuotientGroup.mk'_surjective N x
    apply Subgroup.mem_bot.mpr
    apply (QuotientGroup.eq_one_iff (N := N) a).2
    apply hpre
    exact (QuotientGroup.eq_one_iff (N := M) (f a)).1 (MonoidHom.mem_ker.mp hx)
  · intro y
    obtain ⟨b, rfl⟩ := QuotientGroup.mk'_surjective M y
    obtain ⟨a, rfl⟩ := hf b
    exact ⟨QuotientGroup.mk' N a, rfl⟩

end ProCGroups.Abelian
