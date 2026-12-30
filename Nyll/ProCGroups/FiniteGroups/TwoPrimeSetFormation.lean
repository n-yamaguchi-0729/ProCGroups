/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.FiniteGroups.AbelianSigmaByAbelianCriterion
public import Nyll.ProCGroups.ProC.MaximalQuotients.ResidualQuotient
public import Nyll.ProCGroups.Topologies.ContinuousMonoidHom

/-! # The finite formation with two prime sets -/

@[expose] public section

noncomputable section

namespace ProCGroups.FiniteGroupClass

open scoped IsMulCommutative

universe u

/-- A finite group of `sigma'`-order with abelian `sigma` commutator.
For nested prime sets the order condition is equivalent to requiring that
the abelianization have `sigma'`-order. -/
def abelianSigmaByAbelianSigma (sigma sigma' : Set ℕ) : FiniteGroupClass.{u} where
  pred := fun G [_] => abelianSigmaByAbelian sigma G ∧ sigmaGroup sigma' G
  finite_of_mem := fun hG => (abelianSigmaByAbelian sigma).finite hG.1
  mem_of_mulEquiv := fun e hG =>
    ⟨(abelianSigmaByAbelian sigma).mem_of_mulEquiv e hG.1,
      (sigmaGroup sigma').mem_of_mulEquiv e hG.2⟩

/-- The two-order description agrees with the commutator and abelianization order conditions. -/
theorem abelianSigmaByAbelianSigma_iff (sigma sigma' : Set ℕ) (h : sigma ⊆ sigma')
    (G : Type u) [Group G] :
    abelianSigmaByAbelianSigma sigma sigma' G ↔
      abelianSigmaByAbelian sigma G ∧ sigmaGroup sigma' (G ⧸ commutator G) := by
  constructor
  · intro hG
    exact ⟨hG.1, (sigmaGroup_quotientClosed sigma') (commutator G) hG.2⟩
  · rintro ⟨hd, hab⟩
    have hd' : sigmaGroup sigma' (commutator G) :=
      ⟨by
        let : Finite G := (abelianSigmaByAbelian sigma).finite hd
        infer_instance,
      fun p hp hp' => hd.2.2 p hp (fun hp0 => hp' (h hp0))⟩
    exact ⟨hd, (sigmaGroup_extensionClosed sigma') (commutator G) hd' hab⟩

/-- The intersection of the two finite varieties is again a finite variety. -/
theorem abelianSigmaByAbelianSigma_variety (sigma sigma' : Set ℕ) :
    Variety (abelianSigmaByAbelianSigma sigma sigma') where
  subgroupClosed := fun H hG =>
    ⟨(abelianSigmaByAbelian_subgroupClosed sigma) H hG.1,
      (sigmaGroup_subgroupClosed sigma') H hG.2⟩
  quotientClosed := by
    intro G _ N _ hG
    exact ⟨(abelianSigmaByAbelian_quotientClosed sigma) N hG.1,
      (sigmaGroup_quotientClosed sigma') N hG.2⟩
  finiteProductClosed := fun hG =>
    ⟨(abelianSigmaByAbelian_finiteProductClosed sigma) (fun i => (hG i).1),
      (sigmaGroup_finiteProductClosed sigma') (fun i => (hG i).2)⟩

/-- The two-prime-set class is closed under isomorphisms, quotients, finite subdirect products,
and subgroups. -/
theorem abelianSigmaByAbelianSigma_formation (sigma sigma' : Set ℕ) :
    Formation (abelianSigmaByAbelianSigma sigma sigma') :=
  variety_formation (abelianSigmaByAbelianSigma_variety sigma sigma')
    (isomClosed (abelianSigmaByAbelianSigma sigma sigma'))

/-- Every finite abelian `sigma'`-group belongs to the mixed formation. -/
theorem abelianSigmaByAbelianSigma_of_commutative (sigma sigma' : Set ℕ)
    {G : Type u} [Group G] [IsMulCommutative G] (hG : sigmaGroup sigma' G) :
    abelianSigmaByAbelianSigma sigma sigma' G := by
  let : Finite G := hG.1
  have hD : commutator G = ⊥ := commutator_eq_bot G
  refine ⟨⟨hG.1, ?_, ?_⟩, hG⟩
  · rw [hD]
    intro x y
    exact Subsingleton.elim _ _
  · rw [hD, Subgroup.card_bot]
    intro p hp _ hdiv
    exact hp.ne_one (Nat.dvd_one.mp hdiv)

/-- A finite extension of an abelian `sigma`-group by an abelian
`sigma'`-group belongs to the two-prime-set formation. -/
theorem abelianSigmaByAbelianSigma_of_extension (sigma sigma' : Set ℕ)
    (h : sigma ⊆ sigma') {G : Type u} [Group G]
    (N : Subgroup G) [N.Normal] (hN : IsMulCommutative N)
    (hG : IsMulCommutative (G ⧸ N)) (hSigma : sigmaGroup sigma N)
    (hSigma' : sigmaGroup sigma' (G ⧸ N)) : abelianSigmaByAbelianSigma sigma sigma' G := by
  have hN' : sigmaGroup sigma' N :=
    ⟨hSigma.1, fun p hp hp' => hSigma.2 p hp (fun hp0 => hp' (h hp0))⟩
  have hTotal := (sigmaGroup_extensionClosed sigma') N hN' hSigma'
  let : Finite G := (sigmaGroup sigma').finite hTotal
  let : IsMulCommutative N := hN
  exact ⟨(abelianSigmaByAbelian_iff_exists_normal sigma G).mpr
    ⟨N, inferInstance, ⟨(sigmaGroup sigma).finite hSigma, fun a b => mul_comm a b⟩,
      hSigma, hG⟩, hTotal⟩

end ProCGroups.FiniteGroupClass

namespace ProCGroups.Abelian.MixedAbelianProSigma.TwoPrimeSet

open ProC FiniteGroupClass

universe u

variable (sigma sigma' : Set ℕ)
variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

/-- The actual residual kernel of the two-prime-set formation. -/
abbrev kernel (G : Type u) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] :
    Subgroup G :=
  proCResidualCore (abelianSigmaByAbelianSigma sigma sigma') G

/-- The maximal pro-formation quotient for the nested prime sets. -/
abbrev Quotient := G ⧸ kernel sigma sigma' G

/-- The quotient projection from the original group. -/
def mk : G →ₜ* Quotient (G := G) sigma sigma' :=
  ContinuousMonoidHom.quotientMk (kernel sigma sigma' G)

/-- The quotient projection is surjective. -/
theorem surjective_mk : Function.Surjective (mk (G := G) sigma sigma') :=
  QuotientGroup.mk'_surjective (kernel sigma sigma' G)

instance quotient_t2Space : T2Space (Quotient (G := G) sigma sigma') := by
  have : IsClosed (kernel sigma sigma' G : Set G) := proCResidualCore_isClosed _ _
  infer_instance

instance quotient_totallyDisconnectedSpace
    [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G] :
    TotallyDisconnectedSpace (Quotient (G := G) sigma sigma') :=
  ProCGroups.totallyDisconnectedSpace_quotient_closedNormal
    (kernel sigma sigma' G) (proCResidualCore_isClosed _ _)

/-- All finite quotients of the residual quotient belong to the formation. -/
theorem quotient_hasOpenNormalBasisInClass
    [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G] :
    HasOpenNormalBasisInClass (abelianSigmaByAbelianSigma sigma sigma')
      (Quotient (G := G) sigma sigma') :=
  proCResidualCoreQuotient_hasOpenNormalBasisInClass
    (abelianSigmaByAbelianSigma_formation sigma sigma')

end ProCGroups.Abelian.MixedAbelianProSigma.TwoPrimeSet
