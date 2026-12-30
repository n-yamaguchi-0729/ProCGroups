/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.NormalSubgroups.SimpleRank.KernelFamilies

/-!
# Growth of simple ranks along finite bases

Binary choices on all extra generators simultaneously give exponential
growth. This implies both linear and doubling bounds in Lemma 8.2.7 of
Ribes–Zalesskii.
-/

@[expose] public section

namespace ProCGroups.NormalSubgroups

open FreeProC Generation ProC
open scoped Cardinal

universe u

variable {C : FiniteGroupClass.{u}} {X F : Type u}
  [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F]
  [T2Space F] [TotallyDisconnectedSpace F]
  {ι : X → F} (hι : IsEpimorphicallyFreeProCGroupOnConvergingSet (C := C) X F ι)


variable {Y E : Type u} [Finite Y]
  [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [CompactSpace E]
  [T2Space E] [TotallyDisconnectedSpace E]
  {κ : Y → E} (hκ : IsEpimorphicallyFreeProCGroupOnConvergingSet (C := C) Y E κ)

variable [Finite X] {S : Type u} [Group S] [TopologicalSpace S] [DiscreteTopology S]
  [IsSimpleGroup S]

include hι hκ

/-- A finite extension of a free basis by k letters multiplies the
rank at each nonabelian finite simple group by at least 2^k. -/
theorem simpleRank_free_exponential [Finite S] (hn : IsNoncommutativeGroup S)
    (h : Nat.card X ≤ Nat.card Y) :
    ↑(2 ^ (Nat.card Y - Nat.card X) : ℕ) * simpleRank S F ≤ simpleRank S E := by
  classical
  let := Fintype.ofFinite X
  let := Fintype.ofFinite Y
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card] at h ⊢
  obtain ⟨e⟩ := Function.Embedding.nonempty_iff_card_le.mpr h
  have hc : #(↥((Set.range e)ᶜ) → Bool) =
      ↑(2 ^ (Fintype.card Y - Fintype.card X) : ℕ) := by
    rw [Cardinal.mk_fintype, Fintype.card_fun, Fintype.card_bool,
      Fintype.card_compl_set, Fintype.card_range]
  have hm := (Cardinal.le_def _ _).mpr (simpleKernels_binary_embedding hι hκ hn e)
  rw [Cardinal.mk_prod, Cardinal.lift_id, Cardinal.lift_id, hc] at hm
  rw [simpleRank_eq_mk_simpleKernels hn, simpleRank_eq_mk_simpleKernels hn]
  exact hm

/-- **Ribes–Zalesskii, Lemma 8.2.7(b).** Adding one generator at least
doubles the S-rank at each nonabelian finite simple group. -/
theorem simpleRank_free_double [Finite S] (hn : IsNoncommutativeGroup S)
    (h : Nat.card Y = Nat.card X + 1) : 2 * simpleRank S F ≤ simpleRank S E := by
  have he := simpleRank_free_exponential hι hκ hn ((Nat.le_succ _).trans h.ge)
  rw [h, Nat.add_sub_cancel_left, pow_one, Nat.cast_ofNat] at he
  exact he

/-- **Ribes–Zalesskii, Lemma 8.2.7(c).** Once there are enough letters
to generate S, the increase of the S-rank is at least the increase of
the size of the free basis. -/
theorem simpleRank_free_growth (hn : IsNoncommutativeGroup S) (hS : C S)
    (hr : topologicalRank S ≤ #X) (h : Nat.card X ≤ Nat.card Y) :
    Nat.card Y - Nat.card X ≤ (simpleRank S E).toNat - (simpleRank S F).toNat := by
  have : Finite S := C.finite hS
  have hp : 0 < (simpleRank S F).toNat :=
    Cardinal.toNat_pos.mpr ⟨((simpleRank_pos_iff_generator_bound hι hS).mpr hr).ne',
      simpleRank_lt_aleph0_of_generators S hι.generates_range⟩
  have he := Cardinal.toNat_le_toNat (simpleRank_free_exponential hι hκ hn h)
    (simpleRank_lt_aleph0_of_generators S hκ.generates_range)
  rw [Cardinal.toNat_mul, Cardinal.toNat_natCast] at he
  have hd : Nat.card Y - Nat.card X + 1 ≤ 2 ^ (Nat.card Y - Nat.card X) :=
    Nat.lt_two_pow_self
  have hh := (Nat.mul_le_mul_right (simpleRank S F).toNat hd).trans he
  rw [Nat.add_mul, one_mul] at hh
  have hl := Nat.mul_le_mul_left (Nat.card Y - Nat.card X) hp
  rw [Nat.succ_eq_add_one, zero_add, mul_one] at hl
  exact Nat.le_sub_of_add_le ((Nat.add_le_add_right hl _).trans hh)

end ProCGroups.NormalSubgroups
