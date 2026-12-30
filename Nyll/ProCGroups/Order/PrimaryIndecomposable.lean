/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.Order.PadicSubgroups

/-!
# Indecomposability at a single prime

The closed subgroups of a procyclic group of prime-power order are
linearly ordered by inclusion. Hence two closed subgroups with trivial
intersection cannot both be nontrivial. This applies in particular to
the p-adic integers and excludes topological product decompositions.
-/

@[expose] public section

namespace ProCGroups

open ProC Supernatural

namespace ProC.HasCyclicOpenNormalBasis

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [TotallyDisconnectedSpace G] {p : Nat.Primes} {n : ℕ∞}

/-- The closed subgroups of a procyclic pro-p group form a chain. -/
theorem closed_le_or_ge (hG : HasCyclicOpenNormalBasis G)
    (ho : supernaturalOrder G = primePower p n) {A B : Subgroup G}
    (ha : IsClosed (A : Set G)) (hb : IsClosed (B : Set G)) : A ≤ B ∨ B ≤ A := by
  have hi (K : Subgroup G) : supernaturalIndex K = primePower p (supernaturalIndex K p) :=
    eq_primePower_of_le ((supernaturalIndex_le_order K).trans ho.le)
  rw [hG.le_iff_supernaturalIndex_le hb, hG.le_iff_supernaturalIndex_le ha,
    hi A, hi B, primePower_le_iff, primePower_le_iff, primePower_self, primePower_self]
  exact le_total _ _

/-- A topological product decomposition of a procyclic pro-p group
has a trivial factor. No separation assumptions on the factors are needed. -/
theorem subsingleton_of_prod_equiv [T2Space G] (hG : HasCyclicOpenNormalBasis G)
    (ho : supernaturalOrder G = primePower p n) {H J : Type*} [Group H] [Group J]
    [TopologicalSpace H] [TopologicalSpace J] (e : G ≃ₜ* H × J) :
    Subsingleton H ∨ Subsingleton J := by
  have : T2Space (H × J) := e.toHomeomorph.t2Space
  let f : G →ₜ* H × J := ⟨e.toMonoidHom, e.continuous⟩
  let a : G →ₜ* H × J := ((ContinuousMonoidHom.fst H J).comp f).prod 1
  let b : G →ₜ* H × J := (1 : G →ₜ* H).prod ((ContinuousMonoidHom.snd H J).comp f)
  rcases hG.closed_le_or_ge ho (ContinuousMonoidHom.isClosed_ker a)
      (ContinuousMonoidHom.isClosed_ker b) with h | h
  · right
    refine (subsingleton_iff_forall_eq (1 : J)).mpr fun y ↦ ?_
    obtain ⟨x, hx⟩ := e.surjective (1, y)
    have ha : x ∈ a.toMonoidHom.ker := by
      change ((e x).1, (1 : J)) = 1
      rw [hx]
      rfl
    have hy : (e x).2 = 1 := congrArg Prod.snd (show b x = 1 from h ha)
    rwa [hx] at hy
  · left
    refine (subsingleton_iff_forall_eq (1 : H)).mpr fun y ↦ ?_
    obtain ⟨x, hx⟩ := e.surjective (y, 1)
    have hb : x ∈ b.toMonoidHom.ker := by
      change ((1 : H), (e x).2) = 1
      rw [hx]
      rfl
    have hy : (e x).1 = 1 := congrArg Prod.fst (show a x = 1 from h hb)
    rwa [hx] at hy

end ProC.HasCyclicOpenNormalBasis

variable {p : ℕ} [Fact p.Prime] {A B : Subgroup (Multiplicative ℤ_[p])}

/-- A nontrivial closed subgroup of the p-adic integers is open and
isomorphic as a topological group to the p-adic integers. -/
theorem open_and_equiv_padicInt_of_ne_bot (ha : IsClosed (A : Set (Multiplicative ℤ_[p])))
    (hne : A ≠ ⊥) :
    IsOpen (A : Set (Multiplicative ℤ_[p])) ∧ Nonempty (A ≃ₜ* Multiplicative ℤ_[p]) := by
  obtain ⟨n, rfl⟩ := exists_eq_ker_padicResidue ha hne
  refine ⟨?_, ⟨(padicResidueKernelEquiv p n).symm⟩⟩
  exact (isOpen_discrete {1}).preimage (padicResidue p n).continuous_toFun

/-- Two disjoint closed subgroups of the p-adic integers cannot both be
nontrivial. -/
theorem eq_bot_or_eq_bot_of_disjoint_padic (ha : IsClosed (A : Set (Multiplicative ℤ_[p])))
    (hb : IsClosed (B : Set (Multiplicative ℤ_[p]))) (hd : Disjoint A B) : A = ⊥ ∨ B = ⊥ :=
  ((hasCyclicOpenNormalBasis_padicInt p).closed_le_or_ge (supernaturalOrder_padicInt p) ha hb).imp
    hd.eq_bot_of_le hd.symm.eq_bot_of_le

/-- **Ribes–Zalesskii, Proposition 2.7.1(d).** The p-adic integers have no
topological decomposition into a product of two nontrivial groups. -/
theorem padicInt_indecomposable {H J : Type*} [Group H] [Group J]
    [TopologicalSpace H] [TopologicalSpace J] (e : Multiplicative ℤ_[p] ≃ₜ* H × J) :
    Subsingleton H ∨ Subsingleton J :=
  (hasCyclicOpenNormalBasis_padicInt p).subsingleton_of_prod_equiv
    (supernaturalOrder_padicInt p) e

end ProCGroups
