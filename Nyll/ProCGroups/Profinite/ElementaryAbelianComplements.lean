/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.Profinite.FrattiniCover
public import Nyll.ProCGroups.ProP.ElementaryAbelianFrattini
public import Nyll.ProCGroups.Topologies.ContinuousMulEquiv
public import Mathlib.GroupTheory.Complement
public import Mathlib.Topology.Instances.ZMod

/-!
# Closed direct factors of elementary abelian profinite groups

The finite quotients detect triviality of the Frattini subgroup. Applying
this to a minimal closed lift of the quotient gives a topological splitting.
-/

@[expose] public section

open ClassFieldTower.ProP
open scoped Pointwise

namespace ProCGroups

variable {p : ℕ} [Fact p.Prime] {A : Type*} [CommGroup A] [TopologicalSpace A]
  [IsTopologicalGroup A] [CompactSpace A] [T2Space A] [TotallyDisconnectedSpace A]

omit [T2Space A] in
/-- The profinite Frattini subgroup of an elementary abelian group is trivial. -/
theorem Frattini.eq_bot_of_prime_exponent (hpow : ∀ x : A, x ^ p = 1) :
    profiniteFrattini A = ⊥ := by
  apply bot_unique
  intro x hx
  apply (mem_closed_iff_forall_openNormal_quotient
    (show IsClosed (↑(⊥ : Subgroup A) : Set A) from isClosed_singleton)).mpr
  intro U
  have hh := mem_profiniteFrattini_iff.mp hx U
  have he : ∀ y : A ⧸ (U : Subgroup A), y ^ p = 1 := by
    intro y
    obtain ⟨a, rfl⟩ := QuotientGroup.mk'_surjective (U : Subgroup A) y
    rw [← map_pow, hpow, map_one]
  rw [frattini_eq_bot_of_prime_exponent he, Subgroup.mem_bot] at hh
  exact ⟨1, Subgroup.one_mem _, (map_one _).trans hh.symm⟩

/-- Every closed subgroup of a profinite abelian group killed by a prime
admits a closed direct complement. The isomorphism is multiplication. -/
theorem exists_closed_complement_of_prime_exponent (hpow : ∀ x : A, x ^ p = 1)
    {B : Subgroup A} (hB : IsClosed (B : Set A)) :
    ∃ C : Subgroup A, IsClosed (C : Set A) ∧ B.IsComplement' C ∧
      ∃ e : (B × C) ≃ₜ* A, ∀ b c, e (b, c) = b.val * c.val := by
  have : IsClosed (B : Set A) := hB
  let q : A →ₜ* A ⧸ B := ⟨QuotientGroup.mk' B, QuotientGroup.continuous_mk⟩
  obtain ⟨C, hC, hk⟩ := Frattini.exists_frattini_cover q (QuotientGroup.mk'_surjective B)
  have : CompactSpace C := isCompact_iff_compactSpace.mp hC.1.1.isCompact
  have : CompactSpace B := isCompact_iff_compactSpace.mp hB.isCompact
  have hc : B.IsComplement' C := by
    apply Subgroup.isComplement'_of_disjoint_and_mul_eq_univ
    · rw [Frattini.eq_bot_of_prime_exponent
        (show ∀ c : C, c ^ p = 1 from fun c ↦ Subtype.ext (hpow c.val))] at hk
      apply Subgroup.disjoint_def.mpr
      intro a ha ha'
      have he : (⟨a, ha'⟩ : C) = 1 := hk ((QuotientGroup.eq_one_iff a).mpr ha)
      exact congrArg Subtype.val he
    · apply Set.eq_univ_of_forall
      intro a
      have ha : q a ∈ C.map q.toMonoidHom := by rw [hC.1.2]; exact Subgroup.mem_top _
      obtain ⟨c, hc, he⟩ := ha
      exact ⟨a / c, QuotientGroup.eq_iff_div_mem.mp he.symm, c, hc, div_mul_cancel _ _⟩
  let m : B × C →* A :=
    { toFun x := x.1.val * x.2.val
      map_one' := one_mul _
      map_mul' x y := mul_mul_mul_comm _ _ _ _ }
  have hm : Continuous m := (continuous_subtypeVal.comp continuous_fst).mul
    (continuous_subtypeVal.comp continuous_snd)
  exact ⟨C, hC.1.1, hc, ContinuousMulEquiv.ofBijectiveCompactToT2 m hm hc, fun _ _ ↦ rfl⟩

/-- **Ribes–Zalesskii, Proposition 2.8.16.** Closed subgroups of an arbitrary
product of cyclic groups of order `p` split as topological direct factors. -/
theorem exists_closed_complement_zmod_product {I : Type*}
    {B : Subgroup (I → Multiplicative (ZMod p))}
    (hB : IsClosed (B : Set (I → Multiplicative (ZMod p)))) :
    ∃ C : Subgroup (I → Multiplicative (ZMod p)),
      IsClosed (C : Set (I → Multiplicative (ZMod p))) ∧ B.IsComplement' C ∧
      ∃ e : (B × C) ≃ₜ* (I → Multiplicative (ZMod p)), ∀ b c, e (b, c) = b.val * c.val := by
  apply exists_closed_complement_of_prime_exponent (p := p) _ hB
  intro x
  funext i
  rw [Pi.pow_apply]
  change p • (x i).toAdd = (0 : ZMod p)
  rw [nsmul_eq_mul, ZMod.natCast_self, zero_mul]

end ProCGroups
