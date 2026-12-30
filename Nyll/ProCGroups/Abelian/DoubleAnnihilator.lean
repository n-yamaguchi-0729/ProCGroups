/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.Abelian.CharacterAnnihilator
public import Nyll.ProCGroups.Abelian.DiscreteBidual

/-!
# Double annihilators and the order dual of closed subgroups

Evaluation carries a closed subgroup onto its double annihilator in the
actual bidual. This gives the order-reversing correspondence between all
closed subgroups of a group and those of its Pontryagin dual.
-/

@[expose] public section

noncomputable section

namespace ProCGroups.Duality

variable {G : Type*} [CommGroup G] [TopologicalSpace G]
  {H K : Subgroup G} {S : Subgroup (PontryaginDual G)}

section Evaluation

variable (e : G ≃ₜ* PontryaginDual (PontryaginDual G))
  (he : ∀ x χ, e x χ = χ x)

include he

/-- Under a surjective evaluation pairing the double annihilator in the bidual
is the image of the closed subgroup. -/
theorem map_eq_double_annihilator [NonarchimedeanGroup G] (hH : IsClosed (H : Set G)) :
    H.map e.toMonoidHom = annihilator (annihilator H) := by
  ext η
  obtain ⟨x, rfl⟩ := e.surjective η
  have hm : e x ∈ H.map e.toMonoidHom ↔ x ∈ H := by
    constructor
    · rintro ⟨y, hy, hyx⟩
      exact e.injective hyx ▸ hy
    · exact fun hx ↦ ⟨x, hx, rfl⟩
  rw [hm]
  have h : e x ∈ annihilator (annihilator H) ↔ x ∈ preannihilator (annihilator H) := by
    rw [mem_preannihilator]
    exact ⟨fun h χ hχ ↦ (he x χ).symm.trans (h χ hχ),
      fun h χ hχ ↦ (he x χ).trans (h χ hχ)⟩
  rw [h, preannihilator_annihilator hH]

/-- Closed subgroups of the dual are determined by their common kernels. -/
theorem annihilator_preannihilator [NonarchimedeanGroup (PontryaginDual G)]
    (hS : IsClosed (S : Set (PontryaginDual G))) :
    annihilator (preannihilator S) = S := by
  refine le_antisymm ?_ (le_annihilator_iff.mpr le_rfl)
  intro χ hχ
  rw [← preannihilator_annihilator hS, mem_preannihilator]
  intro η hη
  obtain ⟨x, rfl⟩ := e.surjective η
  rw [he]
  exact mem_annihilator.mp hχ (mem_preannihilator.mpr fun ψ hψ ↦
    (he x ψ).symm.trans (hη ψ hψ))

/-- The two annihilator operations form an anti-isomorphism between the
partially ordered sets of closed subgroups. -/
def annihilatorOrderIso [NonarchimedeanGroup G] [NonarchimedeanGroup (PontryaginDual G)]
    (he : ∀ x χ, e x χ = χ x) :
    ClosedSubgroup G ≃o (ClosedSubgroup (PontryaginDual G))ᵒᵈ where
  toFun H := OrderDual.toDual
    ⟨annihilator H.toSubgroup, isClosed_annihilator H.toSubgroup⟩
  invFun S :=
    ⟨preannihilator (OrderDual.ofDual S).toSubgroup,
      isClosed_preannihilator (OrderDual.ofDual S).toSubgroup⟩
  left_inv H := ClosedSubgroup.toSubgroup_injective (preannihilator_annihilator H.isClosed')
  right_inv S := OrderDual.ofDual.injective (ClosedSubgroup.toSubgroup_injective
    (annihilator_preannihilator e he (OrderDual.ofDual S).isClosed'))
  map_rel_iff' {H K} := annihilator_le_iff (K := H.toSubgroup) K.isClosed'

/-- Taking annihilators exchanges intersection with product whenever
the product of the annihilators is closed. -/
theorem annihilator_inf_of_isClosed [NonarchimedeanGroup G]
    [NonarchimedeanGroup (PontryaginDual G)] (hH : IsClosed (H : Set G))
    (hK : IsClosed (K : Set G))
    (hc : IsClosed (↑(annihilator H ⊔ annihilator K) : Set (PontryaginDual G))) :
    annihilator (H ⊓ K) = annihilator H ⊔ annihilator K := by
  have h := annihilator_preannihilator e he hc
  rw [preannihilator_sup, preannihilator_annihilator hH, preannihilator_annihilator hK] at h
  exact h

end Evaluation

section Profinite

variable [IsTopologicalGroup G] [CompactSpace G] [TotallyDisconnectedSpace G]

/-- **Ribes–Zalesskii, Proposition 2.9.9**, for a profinite abelian group. -/
theorem profinite_double_annihilator (hH : IsClosed (H : Set G)) :
    H.map profiniteBidualEquiv.toMonoidHom = annihilator (annihilator H) := by
  have : NonarchimedeanGroup G := nonarchimedean_of_profinite
  exact map_eq_double_annihilator profiniteBidualEquiv profiniteBidualEquiv_apply hH

/-- **Ribes–Zalesskii, Proposition 2.9.10(b)**, for two closed subgroups
of a profinite abelian group. -/
theorem profinite_annihilator_inf (hH : IsClosed (H : Set G)) (hK : IsClosed (K : Set G)) :
    annihilator (H ⊓ K) = annihilator H ⊔ annihilator K := by
  have : NonarchimedeanGroup G := nonarchimedean_of_profinite
  have : NonarchimedeanGroup (PontryaginDual G) := nonarchimedean_of_discrete
  exact annihilator_inf_of_isClosed profiniteBidualEquiv profiniteBidualEquiv_apply hH hK
    (isClosed_discrete _)

end Profinite

section Discrete

variable [DiscreteTopology G]

/-- **Ribes–Zalesskii, Proposition 2.9.9**, for a discrete torsion abelian group. -/
theorem discrete_double_annihilator (ht : IsMulTorsion G) (H : Subgroup G) :
    H.map (discreteBidualEquiv ht).toMonoidHom = annihilator (annihilator H) := by
  have : NonarchimedeanGroup G := nonarchimedean_of_discrete
  exact map_eq_double_annihilator (discreteBidualEquiv ht) (discreteBidualEquiv_apply ht)
    (isClosed_discrete _)

/-- **Ribes–Zalesskii, Proposition 2.9.10(b)**, for two subgroups of a discrete
torsion abelian group. Compactness ensures the product on the right is closed. -/
theorem discrete_annihilator_inf (ht : IsMulTorsion G) (H K : Subgroup G) :
    annihilator (H ⊓ K) = annihilator H ⊔ annihilator K := by
  have : NonarchimedeanGroup G := nonarchimedean_of_discrete
  have := dualGroup_totallyDisconnected_of_discrete_torsion G ht
  have : NonarchimedeanGroup (PontryaginDual G) := nonarchimedean_of_profinite
  apply annihilator_inf_of_isClosed (discreteBidualEquiv ht) (discreteBidualEquiv_apply ht)
    (isClosed_discrete _) (isClosed_discrete _)
  rw [Subgroup.mul_normal]
  exact ((isClosed_annihilator H).isCompact.mul (isClosed_annihilator K).isCompact).isClosed

end Discrete

end ProCGroups.Duality
