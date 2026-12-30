/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.NormalSubgroups.SimpleRank.PrimeRank
public import Nyll.ProCGroups.FreeProC.ResidualQuotients.Idempotence
public import Nyll.ProCGroups.FreeProC.ResidualQuotients.ConvergingComparison
public import Nyll.ProCGroups.FiniteGroups.AllFinite
public import Nyll.ProCGroups.FiniteGroups.Solvable

/-!
# Prime ranks of kernels of maximal prosolvable quotients

The prosolvable residual has no nontrivial finite solvable quotients.
In particular, all its prime ranks vanish. This applies to the comparison
between a free profinite and a free prosolvable group on the same basis.
-/

@[expose] public section

namespace ProCGroups.NormalSubgroups

open FiniteGroupClass FreeProC ProC

universe u

variable {F : Type u} [Group F] [TopologicalSpace F] [IsTopologicalGroup F]
  [CompactSpace F] [T2Space F] [TotallyDisconnectedSpace F]

/-- A compact subgroup equal to the prosolvable residual has zero
rank at each prime. -/
theorem pRank_eq_zero_of_eq_solvable_residual {K : Subgroup F} [CompactSpace K]
    (hk : K = proCResidualCore solvable F) (p : ℕ) [Fact p.Prime] :
    pRank p K = 0 := by
  subst K
  have := isSimpleGroup_primeCyclic p
  apply (simpleRank_eq_zero_iff _).mpr
  rintro ⟨f, hf⟩
  let L := f.toMonoidHom.ker
  let Q := proCResidualCore solvable F ⧸ L
  let e : Q ≃ₜ* Multiplicative (ZMod p) :=
    ContinuousMonoidHom.quotientContinuousMulEquivOfSurjective f hf rfl
  have hs : solvable Q := by
    refine ⟨Finite.of_surjective e.symm e.symm.surjective, Group.isSolvable_of_comm ?_⟩
    intro a b
    apply e.injective
    rw [map_mul, map_mul, mul_comm]
  have ho : IsOpen (L : Set (proCResidualCore solvable F)) :=
    (isOpen_discrete ({1} : Set (Multiplicative (ZMod p)))).preimage f.continuous
  have := QuotientGroup.discreteTopology ho
  have ht := eq_top_of_proCResidualCore_quotient solvable_formation solvable_extensionClosed L
    (ContinuousMonoidHom.isClosed_ker f) (.of_finite_discrete_mem hs)
  obtain ⟨a, ha⟩ := exists_ne (1 : Multiplicative (ZMod p))
  obtain ⟨x, hx⟩ := hf a
  exact ha (hx.symm.trans (show x ∈ L by rw [ht]; exact Subgroup.mem_top x))

/-- **Ribes–Zalesskii, Exercise 8.2.8(3).** For every prime, the kernel
of the canonical map from the free profinite group to the free
prosolvable group has zero p-rank. The basis can have any size. -/
theorem pRank_ker_free_prosolvable {X : Type u} {ι : X → F}
    (hι : IsEpimorphicallyFreeProCGroupOnConvergingSet (C := allFinite) X F ι)
    {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G] {κ : X → G}
    (hκ : IsEpimorphicallyFreeProCGroupOnConvergingSet (C := solvable) X G κ)
    (p : ℕ) [Fact p.Prime] :
    pRank p (hι.changeFormation (D := solvable) (fun h ↦ h.1) hκ).toMonoidHom.ker = 0 :=
  pRank_eq_zero_of_eq_solvable_residual
    (hι.ker_changeFormation solvable_formation (fun h ↦ h.1) hκ) p

end ProCGroups.NormalSubgroups
