/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.FreeProC.Pointed.DiscreteSystem

/-!
# Pointed free groups as limits of finite-rank free groups

Realize the comparison over all discrete quotients of the pointed
generating space, for every formation of finite groups.
-/

@[expose] public section

noncomputable section

namespace ProCGroups.FreeProC.Space

open FiniteGroupClass Generation InverseSystems ProC

universe u

variable {C : FiniteGroupClass.{u}} (hC : C.Formation)
    {X : Type u} [TopologicalSpace X] [CompactSpace X] [T2Space X]
    [TotallyDisconnectedSpace X] {b : X}
    {F : Type u} [Group F] [TopologicalSpace F] [IsTopologicalGroup F]
    [CompactSpace F] [T2Space F] [TotallyDisconnectedSpace F]
    {ι : X → F} (hι : IsEpimorphicallyPointedFreeProCGroupOn (C := C) X b F ι)

/-- **Ribes–Zalesskii, Proposition 3.3.9(b).** The free group on a
pointed profinite space is the inverse limit of the finite-rank free
groups over its discrete pointed quotients. -/
def discreteLimitEquiv : F ≃ₜ* (discreteFreeSystem hC b).inverseLimit := by
  let S := discreteQuotientSystem X
  have : ∀ Q, DiscreteTopology (S.X Q) := fun Q ↦ by
    let R : DiscreteQuotient X := Q
    exact inferInstanceAs (DiscreteTopology R)
  have : ∀ Q, Finite (S.X Q) := fun Q ↦ by
    let R : DiscreteQuotient X := Q
    exact inferInstanceAs (Finite R)
  exact inverseLimitEquiv hC S (fun h ↦ Or.inr (discreteSystem_surjective h))
    directed_id hι (homeomorph_inverseLimit_discreteQuotientSystem X)

/-- Each marked letter projects to the letter of its class in a
discrete quotient, with the basepoint class sent to one. -/
@[simp]
theorem projection_discreteLimitEquiv (Q : DiscreteQuotient X) (x : X) :
    (discreteFreeSystem hC b).projection (OrderDual.toDual Q)
      (discreteLimitEquiv hC hι (ι x)) = generator hC {Q.proj b} (Q.proj x) := by
  unfold discreteLimitEquiv
  rw [inverseLimitEquiv, IsEpimorphicallyPointedFreeProCGroupOn.equiv_apply]
  rfl

end ProCGroups.FreeProC.Space
