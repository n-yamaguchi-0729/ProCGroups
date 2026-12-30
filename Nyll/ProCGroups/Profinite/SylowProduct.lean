/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.Profinite.PronilpotentSeparation

/-!
# A pronilpotent group as the product of its Sylow subgroups

Each factor projection is a retraction onto the actual subgroup.
Prescribed components can be realized at finitely many primes by
successive corrections, and at all primes by compactness.
-/

@[expose] public section

noncomputable section

namespace ProCGroups

open ProC FiniteGroupClass

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G]
  {p q : ℕ} [Fact p.Prime] [Fact q.Prime] {H K : Subgroup G}

/-- Retraction onto a Sylow subgroup of a pronilpotent group. -/
def IsProfiniteSylow.retraction (hH : IsProfiniteSylow p H)
    (h : HasOpenNormalBasisInClass nilpotent G) : G →ₜ* H where
  toMonoidHom := (hH.quotientEquiv h).symm.toMulEquiv.toMonoidHom.comp
    (QuotientGroup.mk' (proCResidualCore (pGroup p) G))
  continuous_toFun := (hH.quotientEquiv h).symm.continuous.comp QuotientGroup.continuous_mk

/-- The retraction preserves the class in the maximal pro-p quotient. -/
theorem IsProfiniteSylow.quotientEquiv_retraction (hH : IsProfiniteSylow p H)
    (h : HasOpenNormalBasisInClass nilpotent G) (x : G) :
    hH.quotientEquiv h (hH.retraction h x) =
      QuotientGroup.mk' (proCResidualCore (pGroup p) G) x :=
  (hH.quotientEquiv h).apply_symm_apply _

/-- The p-component of an element in the p-Sylow subgroup. -/
theorem IsProfiniteSylow.retraction_self (hH : IsProfiniteSylow p H)
    (h : HasOpenNormalBasisInClass nilpotent G) (x : H) :
    hH.retraction h x.val = x :=
  (hH.quotientEquiv h).symm_apply_apply x

/-- The p-component of an element in a different Sylow subgroup. -/
theorem IsProfiniteSylow.retraction_of_ne (hH : IsProfiniteSylow p H)
    (hK : IsProfiniteSylow q K) (h : HasOpenNormalBasisInClass nilpotent G)
    (hpq : p ≠ q) (x : K) : hH.retraction h x.val = 1 := by
  apply (hH.quotientEquiv h).injective
  rw [map_one, hH.quotientEquiv_retraction]
  exact (QuotientGroup.eq_one_iff _).mpr (hK.le_residual_of_ne hpq.symm x.property)

local instance primeFact (p : Nat.Primes) : Fact p.val.Prime := ⟨p.property⟩

variable (h : HasOpenNormalBasisInClass nilpotent G)
  (P : Nat.Primes → Subgroup G) (hP : ∀ p, IsProfiniteSylow p.val (P p))

/-- Every prescription of Sylow components has a simultaneous solution. -/
theorem exists_sylow_components (y : ∀ p, P p) :
    ∃ g : G, ∀ p, (hP p).retraction h g = y p := by
  classical
  let C (p : Nat.Primes) := {g : G | (hP p).retraction h g = y p}
  have hc (p) : IsClosed (C p) :=
    isClosed_eq ((hP p).retraction h).continuous continuous_const
  have hne (s : Finset Nat.Primes) : (⋂ p ∈ s, C p).Nonempty := by
    suffices ∃ g : G, ∀ p ∈ s, (hP p).retraction h g = y p by
      obtain ⟨g, hg⟩ := this
      exact ⟨g, Set.mem_iInter₂.mpr hg⟩
    induction s using Finset.induction_on with
    | empty => exact ⟨1, fun p hp ↦ (Finset.notMem_empty p hp).elim⟩
    | @insert p s hp ih =>
      obtain ⟨g, hg⟩ := ih
      let z : P p := y p * ((hP p).retraction h g)⁻¹
      refine ⟨z.val * g, fun q hq ↦ ?_⟩
      rw [map_mul]
      rcases Finset.mem_insert.mp hq with rfl | hq
      · rw [(hP _).retraction_self]
        exact inv_mul_cancel_right _ _
      · have hqp : q.val ≠ p.val := fun he ↦ hp ((Subtype.ext he : q = p) ▸ hq)
        rw [(hP q).retraction_of_ne (hP p) h hqp, one_mul, hg q hq]
  obtain ⟨g, hg⟩ := CompactSpace.iInter_nonempty hc hne
  exact ⟨g, Set.mem_iInter.mp hg⟩

/-- **Ribes–Zalesskii, Proposition 2.3.8, product decomposition.**
A pronilpotent group is topologically isomorphic to the product of its
Sylow subgroups, including trivial factors for primes absent from its order. -/
def sylowProductEquiv : G ≃ₜ* ∀ p, P p := by
  let f : G →* ∀ p, P p := MonoidHom.pi fun p ↦ ((hP p).retraction h).toMonoidHom
  have hc : Continuous f := continuous_pi fun p ↦ ((hP p).retraction h).continuous
  refine ContinuousMulEquiv.ofBijectiveCompactToT2 f hc ⟨?_, ?_⟩
  · intro x y he
    apply div_eq_one.mp
    apply eq_one_of_mem_prime_residuals h
    intro p hp
    let q : Nat.Primes := ⟨p, hp.out⟩
    have heq := congrArg ((hP q).quotientEquiv h)
      (show (hP q).retraction h x = (hP q).retraction h y from congrFun he q)
    rw [IsProfiniteSylow.quotientEquiv_retraction,
      IsProfiniteSylow.quotientEquiv_retraction] at heq
    exact QuotientGroup.eq_iff_div_mem.mp heq
  · intro y
    obtain ⟨g, hg⟩ := exists_sylow_components h P hP y
    exact ⟨g, funext hg⟩

/-- The coordinates of the product equivalence are the canonical retractions. -/
theorem sylowProductEquiv_apply (x : G) (p : Nat.Primes) :
    sylowProductEquiv h P hP x p = (hP p).retraction h x := rfl

end ProCGroups
