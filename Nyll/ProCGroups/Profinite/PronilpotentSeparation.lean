/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.Profinite.Pronilpotent
public import Nyll.ProCGroups.ProC.MaximalQuotients.ResidualPrimeExclusion
public import Nyll.ProCGroups.ProC.MaximalQuotients.ResidualFiniteDescent
public import Nyll.ProCGroups.ProC.PrimeSeparation

/-!
# Separating the Sylow factors of a pronilpotent group

Finite nilpotent quotients show that all prime-power quotients taken
together separate the points. On a Sylow subgroup only one of the
resulting projections can be nontrivial, so it must be injective.
-/

@[expose] public section

noncomputable section

namespace ProCGroups

open FiniteGroupClass ProC ProC.OpenNormalSubgroup

universe u

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G]

/-- The maximal pro-p quotients of a pronilpotent group, for all primes p
together, separate its elements. -/
theorem eq_one_of_mem_prime_residuals (h : HasOpenNormalBasisInClass nilpotent G)
    {x : G} (hx : ∀ (p : ℕ) [Fact p.Prime], x ∈ proCResidualCore (pGroup p) G) : x = 1 := by
  apply eq_of_forall_quotientProj_eq
  intro U
  let Q := G ⧸ (U : Subgroup G)
  have hQ : Group.IsNilpotent Q :=
    (h.hasAllOpenNormalQuotientsInClass_of_basis_of_quotientClosed
      nilpotent_isomClosed nilpotent_quotientClosed U).2
  obtain ⟨e⟩ := (Group.isNilpotent_of_finite_tfae.out 1 5).mp hQ
  rw [map_one]
  apply e.symm.injective
  rw [map_one]
  funext p P
  have hp : Fact p.val.Prime := ⟨Nat.prime_of_mem_primeFactors p.property⟩
  let eval : Q →* P :=
    { toFun := fun y ↦ e.symm y p P
      map_one' := by rw [map_one]; rfl
      map_mul' := fun a b ↦ by rw [map_mul]; rfl }
  let f : G →ₜ* P := ⟨eval.comp (quotientProj U).toMonoidHom,
    (show Continuous eval from continuous_of_discreteTopology).comp (quotientProj U).continuous⟩
  have hP : pGroup p.val P := ⟨inferInstance, P.isPGroup⟩
  exact proCResidualCore_le_ker_of_continuousMonoidHom_to_proC
    (pGroup_fullFormation p.val).hereditary f
    (HasOpenNormalBasisInClass.of_finite_discrete
      (pGroup_fullFormation p.val).melnikovFormation.formation.quotientClosed hP)
    (hx p.val)

variable {p q : ℕ} [Fact p.Prime] [Fact q.Prime] {H : Subgroup G}

omit [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G] in
/-- A Sylow subgroup is killed by every other maximal prime-power quotient. -/
theorem IsProfiniteSylow.le_residual_of_ne (hH : IsProfiniteSylow p H) (hpq : p ≠ q) :
    H ≤ proCResidualCore (pGroup q) G := by
  rw [← sigmaGroup_singleton_eq_pGroup]
  exact subgroup_le_sigmaResidualCore_of_proP p hpq H hH.proP

/-- In a pronilpotent group, a Sylow subgroup meets the corresponding
residual kernel trivially. -/
theorem IsProfiniteSylow.disjoint_residual (hH : IsProfiniteSylow p H)
    (h : HasOpenNormalBasisInClass nilpotent G) :
    Disjoint H (proCResidualCore (pGroup p) G) := by
  apply Subgroup.disjoint_def.mpr
  intro x hx hr
  apply eq_one_of_mem_prime_residuals h
  intro q hq
  by_cases he : p = q
  · subst q
    exact hr
  exact hH.le_residual_of_ne he hx

attribute [local instance] proCResidualCore_isClosed

/-- The canonical map from a Sylow subgroup of a pronilpotent group
to the maximal pro-p quotient is a topological isomorphism. -/
def IsProfiniteSylow.quotientEquiv (hH : IsProfiniteSylow p H)
    (h : HasOpenNormalBasisInClass nilpotent G) :
    H ≃ₜ* G ⧸ proCResidualCore (pGroup p) G := by
  let R := proCResidualCore (pGroup p) G
  have : TotallyDisconnectedSpace (G ⧸ R) :=
    totallyDisconnectedSpace_quotient_closedNormal R (proCResidualCore_isClosed _ _)
  have : CompactSpace H := isCompact_iff_compactSpace.mp hH.isClosed.isCompact
  let f : G →ₜ* G ⧸ R := ⟨QuotientGroup.mk' R, QuotientGroup.continuous_mk⟩
  have hm := hH.map_eq_top (proCResidualCoreQuotient_hasOpenNormalBasisInClass
    (pGroup_fullFormation p).melnikovFormation.formation) f (QuotientGroup.mk'_surjective R)
  refine ContinuousMulEquiv.ofBijectiveCompactToT2 (f.toMonoidHom.comp H.subtype)
    (f.continuous.comp continuous_subtypeVal) ⟨?_, ?_⟩
  · intro x y he
    apply Subtype.ext
    exact div_eq_one.mp (Subgroup.disjoint_def.mp (hH.disjoint_residual h)
      (H.div_mem x.property y.property) (QuotientGroup.eq_iff_div_mem.mp he))
  · intro y
    obtain ⟨x, hx, hxy⟩ := (show y ∈ H.map f.toMonoidHom from hm.symm ▸ Subgroup.mem_top y)
    exact ⟨⟨x, hx⟩, hxy⟩

/-- The isomorphism is given by restriction of the quotient map. -/
theorem IsProfiniteSylow.quotientEquiv_apply (hH : IsProfiniteSylow p H)
    (h : HasOpenNormalBasisInClass nilpotent G) (x : H) :
    hH.quotientEquiv h x = QuotientGroup.mk' (proCResidualCore (pGroup p) G) x.val := rfl

end ProCGroups
