/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.FreeProC.Examples.ResidueCoordinates
public import Nyll.ProCGroups.FreeProC.ResidualQuotients.ConvergingComparison
public import Nyll.ProCGroups.NormalSubgroups.SimpleRank.Frattini
public import Nyll.ProCGroups.ProC.MaximalQuotients.UniversalProperty

/-!
# Prime-exponent quotients of free pro-p groups

The maximal elementary abelian quotient of the free group on X is
the product of copies of the prime field indexed by X. The comparison
map takes the free generators to the standard coordinate vectors.
-/

@[expose] public section

noncomputable section

namespace ProCGroups

open ClassFieldTower.ProP ProC FiniteGroupClass FreeProC NormalSubgroups

universe u

variable {p : ℕ} [Fact p.Prime] {F : Type u} [Group F] [TopologicalSpace F]
  [IsTopologicalGroup F] [CompactSpace F] [T2Space F] [TotallyDisconnectedSpace F]

/-- The Frattini quotient of any pro-p group is a product of copies
of the cyclic group of order p, indexed by independent prime quotients. -/
def Frattini.quotientEquivPrimeProduct (hF : HasPGroupOpenNormalBasis p F) :
    (F ⧸ profiniteFrattini F) ≃ₜ*
      (simpleBasis (Multiplicative (ZMod p)) F → Multiplicative (ZMod p)) :=
  ContinuousMonoidHom.quotientContinuousMulEquivOfSurjective
    (simplePowerProjection _ F) (simplePowerProjection_surjective _ F)
    (Frattini.ker_primePowerProjection hF)

/-- A pro-p group's Frattini subgroup contains its residual for
finite abelian groups of exponent dividing p. -/
theorem Frattini.residualCore_abelianExponent_le (hF : HasPGroupOpenNormalBasis p F) :
    proCResidualCore (abelianExponent p) F ≤ profiniteFrattini F := by
  have h := isFree_product_zmod p (simpleBasis (Multiplicative (ZMod p)) F)
  exact proCResidualCore_le_of_proCQuotient _ Frattini.isClosed_profiniteFrattini
    (h.hasOpenNormalBasisInClass.ofContinuousMulEquiv
      (Frattini.quotientEquivPrimeProduct hF).symm)

/-- Every finite elementary abelian group at p is a p-group. -/
theorem FiniteGroupClass.abelianExponent_le_pGroup {Q : Type u} [Group Q]
    (h : abelianExponent p Q) : pGroup p Q := by
  refine ⟨h.1, fun x ↦ ⟨1, ?_⟩⟩
  rw [pow_one, h.2.2]

namespace FreeProC.IsEpimorphicallyFreeProCGroupOnConvergingSet

variable {X : Type u} {ι : X → F}
  (hι : IsEpimorphicallyFreeProCGroupOnConvergingSet (C := pGroup p) X F ι)

/-- The comparison with the elementary abelian free group on the same basis. -/
def primeQuotient : F →ₜ* (X → Multiplicative (ZMod p)) :=
  hι.changeFormation abelianExponent_le_pGroup (isFree_product_zmod p X)

/-- The comparison takes generators to the coordinate vectors. -/
theorem primeQuotient_apply (i : X) :
    hι.primeQuotient (ι i) = coordinateGenerator (ZMod p) i :=
  hι.changeFormation_apply abelianExponent_le_pGroup (isFree_product_zmod p X) i

/-- The comparison is a quotient map. -/
theorem primeQuotient_surjective : Function.Surjective hι.primeQuotient :=
  hι.changeFormation_surjective abelianExponent_le_pGroup (isFree_product_zmod p X)

/-- For any cardinality of the generating family, the kernel of the
comparison with the elementary abelian free group is the Frattini subgroup. -/
theorem ker_primeQuotient : hι.primeQuotient.toMonoidHom.ker = profiniteFrattini F := by
  have hF := hι.hasOpenNormalBasisInClass
  apply le_antisymm
  · exact le_trans (le_of_eq (hι.ker_changeFormation
      (variety_formation (abelianExponent_variety p) (abelianExponent p).isomClosed)
      abelianExponent_le_pGroup (isFree_product_zmod p X)))
      (Frattini.residualCore_abelianExponent_le hF)
  intro x hx
  change hι.primeQuotient x = 1
  funext i
  exact closedPowerCommutator_le_character_ker
    ((SimpleProduct.coord _ i).comp hι.primeQuotient)
    (profiniteFrattini_le_closedPowerCommutator hF hx)

end FreeProC.IsEpimorphicallyFreeProCGroupOnConvergingSet

end ProCGroups
