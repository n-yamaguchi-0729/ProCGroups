/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ProCGroups.Abelian.Transfer
public import Nyll.ProCGroups.Topologies.ContinuousMulEquiv

/-! # Transfer of an element killed in the larger abelianization -/

public section

open ProCGroups.Abelian ProCGroups.ProC

namespace ProCGroups.FiniteStepSolvableQuotients

variable {A G : Type*} [Group A] [Group G] [TopologicalSpace A] [TopologicalSpace G]
    [IsTopologicalGroup A] [IsTopologicalGroup G] [CompactSpace A] [T2Space G]

/-- For a normal subgroup of finite index, a class killed by the map on
abelianizations has conjugates whose product is trivial in the smaller
abelianization. There is one conjugate for each coset. -/
theorem exists_conjugates_prod_eq_one
    (i : A →ₜ* G) (hi : Function.Injective i)
    (hN : i.toMonoidHom.range.Normal) (hf : i.toMonoidHom.range.FiniteIndex)
    (a : A) (ha : TopologicalAbelianization.mk G (i a) = 1) :
    ∃ b : Fin i.toMonoidHom.range.index → A,
      (∀ j, ∃ g : G, i (b j) = g * i a * g⁻¹) ∧
      ∏ j, TopologicalAbelianization.mk A (b j) = 1 := by
  let H := i.toMonoidHom.range
  have ho : IsOpen (H : Set G) :=
    H.isOpen_of_isClosed_of_finiteIndex (isCompact_range i.continuous).isClosed
  let N : OpenNormalSubgroup G := ⟨⟨H, ho⟩, hN⟩
  let e : A ≃ₜ* H := ContinuousMulEquiv.ofBijectiveCompactToT2
    i.toMonoidHom.rangeRestrict (i.continuous.subtype_mk _)
    ⟨fun _ _ h ↦ hi (congrArg Subtype.val h), i.toMonoidHom.rangeRestrict_surjective⟩
  let : Fintype (G ⧸ H) := Fintype.ofFinite _
  let t : G ⧸ H ≃ Fin H.index := Fintype.equivFinOfCardEq Fintype.card_eq_nat_card
  let s := quotientOpenSubgroupSection H
  let v (q : G ⧸ H) : H := openNormalTransferTerm N q (i a)
  have hv (q : G ⧸ H) : (v q).val = (s q)⁻¹ * i a * s q := by
    have hq : QuotientGroup.mk' H (i a) * q = q := by
      rw [QuotientGroup.mk'_apply, (QuotientGroup.eq_one_iff (N := H) (i a)).mpr ⟨a, rfl⟩, one_mul]
    change (s (QuotientGroup.mk' H (i a) * q))⁻¹ * i a * s q = _
    rw [hq]
  refine ⟨fun j ↦ e.symm (v (t.symm j)), ?_, ?_⟩
  · intro j
    refine ⟨(s (t.symm j))⁻¹, ?_⟩
    rw [inv_inv, ← hv]
    exact congrArg Subtype.val (e.apply_symm_apply _)
  · apply (TopologicalAbelianization.congr e).injective
    rw [map_one, map_prod]
    simp only [TopologicalAbelianization.congr_apply_mk, ContinuousMulEquiv.apply_symm_apply]
    rw [Equiv.prod_comp t.symm (fun q ↦ TopologicalAbelianization.mk H (v q))]
    change openNormalTransferTopologicalAbelianization N
      (TopologicalAbelianization.mk G (i a)) = 1
    rw [ha, map_one]

end ProCGroups.FiniteStepSolvableQuotients
