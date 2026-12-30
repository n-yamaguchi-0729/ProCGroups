/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ProCGroups.Abelian.AbelianModPower
public import Nyll.ProCGroups.Abelian.PowerQuotientAction
public import Nyll.ProCGroups.Abelian.TopologicalAbelianizationFunctoriality

/-! # Conjugation on abelianizations modulo powers -/

@[expose] public noncomputable section

universe u

namespace ProCGroups.Abelian

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

/-- The quotient by a normal subgroup acts by conjugation on that
subgroup's abelianization modulo `n`. -/
def quotientConjugationAbelianModPower (N : Subgroup G) [N.Normal] (n : ℕ) :
    G ⧸ N →* MulAut (abelianModPower N n) :=
  (powerQuotientAction n).comp (quotientConjugationTopologicalAbelianizationMap N)

/-- Formula on representatives for the conjugation action. -/
theorem quotientConjugationAbelianModPower_mk (N : Subgroup G) [N.Normal]
    (n : ℕ) (g : G) (x : N) :
    quotientConjugationAbelianModPower N n (QuotientGroup.mk' N g)
      (abelianModPowerMk N n x) = abelianModPowerMk N n (MulAut.conjNormal g x) := rfl

end ProCGroups.Abelian
