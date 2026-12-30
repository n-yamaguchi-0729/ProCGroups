/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.FreeProC.Examples.FiniteSupportLifts
public import Nyll.ProCGroups.FreeProC.Examples.RankOne

/-!
# The free proabelian group on a set converging to one
-/

@[expose] public section

noncomputable section

namespace ProCGroups.FreeProC

open Completion FiniteGroupClass Generation ProC

universe u

/-- The standard vector with the ring unit at the given coordinate,
in multiplicative notation for addition. -/
def coordinateGenerator (R : Type) [Ring R] {X : Type u} (i : X) : X → Multiplicative R := by
  classical
  exact Pi.mulSingle i (Multiplicative.ofAdd 1)

/-- The distinguished coordinate contains the unit of the ring. -/
@[simp]
theorem coordinateGenerator_same (R : Type) [Ring R] {X : Type u} (i : X) :
    coordinateGenerator R i i = Multiplicative.ofAdd 1 := by
  classical
  exact Pi.mulSingle_eq_same i _

/-- Each other coordinate vanishes. -/
theorem coordinateGenerator_ne (R : Type) [Ring R] {X : Type u} {i j : X} (h : j ≠ i) :
    coordinateGenerator R i j = 1 := by
  classical
  exact Pi.mulSingle_eq_of_ne h _

/-- **Ribes–Zalesskii, Example 3.3.8(c).** The free proabelian group
on a set converging to one is the direct product of copies of the
additive profinite integers with its standard coordinate vectors. -/
theorem isFree_product_profiniteInteger (X : Type u) :
    IsEpimorphicallyFreeProCGroupOnConvergingSet (C := abelian)
      X (X → Multiplicative ProfiniteInteger) (coordinateGenerator ProfiniteInteger) := by
  classical
  apply isFree_mulSingle (variety_formation abelian_variety abelian.isomClosed)
    (b := Multiplicative.ofAdd (1 : ProfiniteInteger))
  · apply HasOpenNormalBasisInClass.of_allOpenNormalQuotients
    intro U
    exact ⟨inferInstance, mul_comm⟩
  · exact topologicallyGenerates_singleton_proCIntegerOne_allFinite
  · intro Q _ _ _ hQ
    have : Finite Q := hQ.1
    exact ⟨hQ.2, fun q ↦ ⟨profinitePowerHom q, profinitePowerHom_one q⟩⟩

end ProCGroups.FreeProC
