/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.Topologies.QuotientMaps

/-! # Deck group under a surjective geometric quotient -/

@[expose] public section

noncomputable section

namespace ProCGroups

universe u

variable {D E : Type u} [Group D] [TopologicalSpace D] [CompactSpace D]
  [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
  (m : D →ₜ* E) (hm : Function.Surjective m)
  (H : OpenSubgroup E) [H.toSubgroup.Normal]

local notation "B" => Subgroup.comap (ContinuousMonoidHom.toMonoidHom m) (OpenSubgroup.toSubgroup H)

/-- The original open normal cover and its image under a surjective
geometric map have the same deck quotient. -/
def coverGeometricDeckEquiv : (D ⧸ B) ≃ₜ* (E ⧸ H.toSubgroup) := by
  have : DiscreteTopology (E ⧸ H.toSubgroup) := QuotientGroup.discreteTopology H.isOpen
  exact QuotientGroup.mapContinuousMulEquivOfSurjective m hm
    (Subgroup.map_comap_eq_self_of_surjective hm H.toSubgroup)
    (fun x hx => by
      change m x ∈ H
      have hx₁ : m x = 1 := hx
      rw [hx₁]
      exact H.one_mem)

/-- The geometric deck comparison applies the original quotient map to
every representative. -/
theorem coverGeometricDeckEquiv_apply_mk (x : D) :
    coverGeometricDeckEquiv m hm H (QuotientGroup.mk' B x) =
      QuotientGroup.mk' H.toSubgroup (m x) := rfl

end ProCGroups
