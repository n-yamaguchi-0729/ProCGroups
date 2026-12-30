/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.FiniteGroups.StandardClasses
public import Nyll.ProCGroups.Profinite.OpenSubgroups
public import Nyll.ProCGroups.ProC.OpenNormalSubgroups.ProCGroup
public import Nyll.ProCGroups.ProC.MaximalQuotients.ResidualProGroupFaithfulness

/-!
# Sigma residual cores when every prime is allowed

If `sigma` contains every prime, every finite quotient is a Sigma-group.
Consequently a profinite group has trivial Sigma residual core. In residue
characteristic zero this applies directly to the set `{0}ᶜ`, allowing the
same prime-to-residue detection theorem to handle both residue characteristics.
-/

@[expose] public section

namespace ProCGroups.ProC

universe u

/-- A profinite group's Sigma residual core is trivial whenever Sigma
contains every prime. Values of Sigma at nonprime naturals do not matter. -/
theorem proCResidualCore_sigma_eq_bot_of_contains_primes
    {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G]
    (sigma : Set ℕ) (hsigma : ∀ p : ℕ, p.Prime → p ∈ sigma) :
    proCResidualCore (FiniteGroupClass.sigmaGroup sigma) G = ⊥ := by
  apply proCResidualCore_eq_bot_of_hasOpenNormalBasisInClass
    (FiniteGroupClass.sigmaGroup_fullFormation sigma).hereditary
  refine HasOpenNormalBasisInClass.of_allOpenNormalQuotients
    (C := FiniteGroupClass.sigmaGroup sigma) (G := G) ?_
  intro U
  refine ⟨openNormalSubgroup_finiteQuotient (G := G) U, ?_⟩
  intro p hp hnotSigma
  exact False.elim (hnotSigma (hsigma p hp))

end ProCGroups.ProC
