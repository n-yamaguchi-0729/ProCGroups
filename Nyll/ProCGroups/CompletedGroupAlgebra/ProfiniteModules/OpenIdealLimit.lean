/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.CompletedGroupAlgebra.ProfiniteModules.OpenTwoSidedIdeals

/-!
# A profinite ring as the limit of finite ring quotients

The ring isomorphism is induced by the quotient homomorphisms. We prove continuity
in both directions. Neither the coefficients nor the quotients need be commutative.
-/

@[expose] public section

noncomputable section

namespace CompletedGroupAlgebra

open ProCGroups.InverseSystems

variable (R : Type*) [Ring R] [TopologicalSpace R]

/-- All two-sided quotient homomorphisms together define a ring map to the limit. -/
def openIdealLimitMap : R →+* (openIdealSystem R).inverseLimit where
  toFun x := ⟨fun i ↦ Ideal.Quotient.mk (openIdealFamily R i) x, fun _ _ _ ↦ rfl⟩
  map_zero' := Subtype.ext (funext fun i ↦ map_zero (Ideal.Quotient.mk (openIdealFamily R i)))
  map_one' := Subtype.ext (funext fun i ↦ map_one (Ideal.Quotient.mk (openIdealFamily R i)))
  map_add' x y := Subtype.ext (funext fun i ↦ map_add (Ideal.Quotient.mk (openIdealFamily R i)) x y)
  map_mul' x y := Subtype.ext (funext fun i ↦ map_mul (Ideal.Quotient.mk (openIdealFamily R i)) x y)

/-- The canonical ring map to the limit is continuous. -/
theorem continuous_openIdealLimitMap : Continuous (openIdealLimitMap R) :=
  (submoduleQuotientLimitMap (openIdealFamily R) (openIdealFamily_antitone R)).continuous

variable [IsTopologicalRing R] [CompactSpace R] [T2Space R] [TotallyDisconnectedSpace R]

/-- Every compatible system of residues modulo open two-sided ideals has exactly
one lift to the ring. -/
theorem openIdealLimitMap_bijective : Function.Bijective (openIdealLimitMap R) := by
  have : Nonempty (OpenIdealIndex R) := ⟨OrderDual.toDual ⟨⊤, isOpen_univ⟩⟩
  refine submoduleQuotientLimitMap_bijective (openIdealFamily R)
    (openIdealFamily_antitone R) (openIdealIndex_directed R)
    (fun i ↦ (OrderDual.ofDual i).property) ?_
  intro U hU
  obtain ⟨I, ho, hs⟩ := (profiniteRing_hasBasis_openTwoSidedIdeal R).mem_iff.mp hU
  exact ⟨OrderDual.toDual ⟨I, ho⟩, hs⟩

/-- The canonical isomorphism to the inverse limit of the finite discrete quotient
rings (Ribes–Zalesskii, Proposition 5.1.2(c) to (e) and (f)). -/
def openIdealLimitEquiv : R ≃+* (openIdealSystem R).inverseLimit :=
  RingEquiv.ofBijective (openIdealLimitMap R) (openIdealLimitMap_bijective R)

/-- The coordinates of the isomorphism are the original ring quotient maps. -/
theorem openIdealLimitEquiv_apply (x : R) (i : OpenIdealIndex R) :
    (openIdealLimitEquiv R x).val i = Ideal.Quotient.mk (openIdealFamily R i) x := rfl

/-- Continuity of the canonical isomorphism. -/
theorem continuous_openIdealLimitEquiv : Continuous (openIdealLimitEquiv R) :=
  continuous_openIdealLimitMap R

/-- Continuity of the inverse lifting compatible residues. -/
theorem continuous_openIdealLimitEquiv_symm : Continuous (openIdealLimitEquiv R).symm := by
  have hd (i : OpenIdealIndex R) : DiscreteTopology ((openIdealSystem R).X i) :=
    (openIdealSystem_finite_discrete R i).2
  have hc : Continuous (openIdealLimitEquiv R).toEquiv := continuous_openIdealLimitMap R
  exact hc.homeoOfEquivCompactToT2.continuous_invFun

end CompletedGroupAlgebra
