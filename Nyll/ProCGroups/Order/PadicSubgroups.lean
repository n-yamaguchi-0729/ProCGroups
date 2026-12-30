/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.Order.PadicResidues

/-!
# Closed subgroups of the p-adic integers

Ribes–Zalesskii, Proposition 2.7.1(b). The kernel of reduction modulo
`p ^ n` consists of the multiples of `p ^ n`. Multiplication by that
scalar identifies the whole group with this subgroup.
-/

@[expose] public section

namespace ProCGroups

open Supernatural

variable (p : ℕ) [Fact p.Prime]

/-- Reduction modulo `p ^ n` has kernel of supernatural index `p ^ n`. -/
theorem supernaturalIndex_ker_padicResidue (n : ℕ) :
    supernaturalIndex (padicResidue p n).toMonoidHom.ker = primePower ⟨p, Fact.out⟩ n := by
  rw [supernaturalIndex_ker _ (padicResidue_surjective p n), supernaturalOrder_zmod]
  exact ofNat_prime_pow ⟨p, Fact.out⟩ n

/-- Multiplication by `p ^ n` is a topological group isomorphism from the
p-adic integers onto the kernel of reduction modulo `p ^ n`. -/
noncomputable def padicResidueKernelEquiv (n : ℕ) :
    Multiplicative ℤ_[p] ≃ₜ* (padicResidue p n).toMonoidHom.ker := by
  let m := (p : ℤ_[p]) ^ n
  let f := (AddMonoidHom.mulLeft m).toMultiplicative
  have h (a) : f a ∈ (padicResidue p n).toMonoidHom.ker :=
    (mem_ker_padicResidue p n _).mpr ⟨a.toAdd, rfl⟩
  refine ContinuousMulEquiv.ofBijectiveCompactToT2 (f.codRestrict _ h) ?_ ⟨?_, ?_⟩
  · have hf : Continuous f := continuous_ofAdd.comp
      ((continuous_const (y := m)).mul continuous_toAdd)
    exact hf.subtype_mk h
  · intro a b hab
    have hn : m ≠ 0 := pow_ne_zero n (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero)
    exact Multiplicative.ext (mul_left_cancel₀ hn (congrArg (fun x ↦ x.val.toAdd) hab))
  · intro y
    obtain ⟨z, hz⟩ := (mem_ker_padicResidue p n y.val).mp y.property
    exact ⟨Multiplicative.ofAdd z, Subtype.ext (Multiplicative.ext hz.symm)⟩

/-- The residue kernel equivalence is given by multiplication. -/
theorem padicResidueKernelEquiv_apply (n : ℕ) (a : Multiplicative ℤ_[p]) :
    (padicResidueKernelEquiv p n a).val.toAdd = (p : ℤ_[p]) ^ n * a.toAdd :=
  rfl

variable {p : ℕ} [Fact p.Prime] {H : Subgroup (Multiplicative ℤ_[p])}

/-- A closed subgroup of index `p ^ n` for finite `n` equals `p ^ n ℤ_p`. -/
theorem eq_ker_padicResidue_of_index (hc : IsClosed (H : Set (Multiplicative ℤ_[p])))
    {n : ℕ} (hi : supernaturalIndex H = primePower ⟨p, Fact.out⟩ n) :
    H = (padicResidue p n).toMonoidHom.ker :=
  ((hasCyclicOpenNormalBasis_padicInt p).eq_iff_supernaturalIndex_eq hc
    (ContinuousMonoidHom.isClosed_ker (padicResidue p n))).mpr
      (hi.trans (supernaturalIndex_ker_padicResidue p n).symm)

/-- A closed subgroup with infinite index exponent is trivial. -/
theorem eq_bot_of_padicIndex_infinite (hc : IsClosed (H : Set (Multiplicative ℤ_[p])))
    (hi : supernaturalIndex H = primePower ⟨p, Fact.out⟩ ⊤) : H = ⊥ :=
  ((hasCyclicOpenNormalBasis_padicInt p).eq_iff_supernaturalIndex_eq hc
    (K := ⊥) isClosed_singleton).mpr (hi.trans (supernaturalOrder_padicInt p).symm)

/-- The p-adic integers have a unique closed subgroup of each possible
index, including the two endpoints. -/
theorem existsUnique_closed_padicIndex (p : ℕ) [Fact p.Prime] (e : ℕ∞) :
    ∃! H : Subgroup (Multiplicative ℤ_[p]),
      IsClosed (H : Set (Multiplicative ℤ_[p])) ∧
      supernaturalIndex H = primePower ⟨p, Fact.out⟩ e := by
  apply (hasCyclicOpenNormalBasis_padicInt p).existsUnique_closed_index
  let q : Nat.Primes := ⟨p, Fact.out⟩
  rw [supernaturalOrder_padicInt]
  change primePower q e ≤ primePower q ⊤
  rw [primePower_le_iff, primePower_self]
  exact le_top

/-- Every nontrivial closed subgroup of the p-adic integers is the kernel
of reduction at a finite level. -/
theorem exists_eq_ker_padicResidue (hc : IsClosed (H : Set (Multiplicative ℤ_[p])))
    (hn : H ≠ ⊥) : ∃ n, H = (padicResidue p n).toMonoidHom.ker := by
  let q : Nat.Primes := ⟨p, Fact.out⟩
  have he : supernaturalIndex H = primePower q (supernaturalIndex H q) :=
    eq_primePower_of_le ((supernaturalIndex_le_order H).trans (supernaturalOrder_padicInt p).le)
  cases h : supernaturalIndex H q using ENat.recTopCoe with
  | top => exact (hn (eq_bot_of_padicIndex_infinite hc (he.trans (congrArg _ h)))).elim
  | coe n => exact ⟨n, eq_ker_padicResidue_of_index hc (he.trans (congrArg _ h))⟩

end ProCGroups
