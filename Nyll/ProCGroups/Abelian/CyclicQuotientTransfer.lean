/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.GroupTheory.SpecificGroups.Cyclic.Subgroup
public import Nyll.ProCGroups.Abelian.TopologicalTransferComparison

/-! # Transfer of a generator of a finite cyclic quotient -/

public section

open scoped BigOperators Pointwise
open MulAction

namespace ProCGroups.Abelian

open ProC FiniteStepSolvableQuotients

/-- If an element generates the finite quotient by an open normal subgroup,
transfer sends its abelianized class to the class of its index power. -/
theorem openNormalTransferTopologicalAbelianization_eq_pow_of_generator
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (N : OpenNormalSubgroup G) [Finite (G ⧸ (N : Subgroup G))] (g : G)
    (hg : Subgroup.zpowers (QuotientGroup.mk' (N : Subgroup G) g) = ⊤) :
    ∃ hpow : g ^ Nat.card (G ⧸ (N : Subgroup G)) ∈ (N : Subgroup G),
      openNormalTransferTopologicalAbelianization N (TopologicalAbelianization.mk G g) =
        TopologicalAbelianization.mk (N : Subgroup G) ⟨_, hpow⟩ := by
  classical
  let H := (N : Subgroup G)
  let p := QuotientGroup.mk' H
  let q := TopologicalAbelianization.mk H
  let : H.FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
  let : Fintype (Quotient (orbitRel (Subgroup.zpowers g) (G ⧸ H))) := Fintype.ofFinite _
  have hpow : g ^ Nat.card (G ⧸ H) ∈ H := by
    apply (QuotientGroup.eq_one_iff (N := H) _).mp
    change p (g ^ _) = 1
    rw [map_pow, ← orderOf_eq_card_of_zpowers_eq_top hg, pow_orderOf_eq_one]
  refine ⟨hpow, ?_⟩
  rw [openNormalTransferTopologicalAbelianization, TopologicalAbelianization.lift_apply_mk,
    openNormalTransferPre_eq_transfer N g,
    MonoidHom.transfer_eq_prod_quotient_orbitRel_zpowers_quot]
  let k (z : Quotient (orbitRel (Subgroup.zpowers g) (G ⧸ H))) :=
    Function.minimalPeriod (g • ·) z.out
  have hk (z : Quotient (orbitRel (Subgroup.zpowers g) (G ⧸ H))) : g ^ k z ∈ H := by
    let t := z.out.out
    have hz : t⁻¹ * g ^ k z * t ∈ H :=
      QuotientGroup.out_conj_pow_minimalPeriod_mem H g z.out
    have hnormal : H.Normal := inferInstance
    have hc := hnormal.conj_mem _ hz t
    rwa [show t * (t⁻¹ * g ^ k z * t) * t⁻¹ = g ^ k z by group] at hc
  let a (z : Quotient (orbitRel (Subgroup.zpowers g) (G ⧸ H))) : H := ⟨g ^ k z, hk z⟩
  have hab (z : Quotient (orbitRel (Subgroup.zpowers g) (G ⧸ H))) :
      q ⟨z.out.out⁻¹ * g ^ k z * z.out.out,
        QuotientGroup.out_conj_pow_minimalPeriod_mem H g z.out⟩ = q (a z) := by
    obtain ⟨m, hm⟩ := Subgroup.mem_zpowers_iff.mp
      (show p z.out.out ∈ Subgroup.zpowers (p g) from hg ▸ Subgroup.mem_top _)
    let b : H := ⟨(g ^ m)⁻¹ * z.out.out, by
      apply (QuotientGroup.eq_one_iff (N := H) _).mp
      change p ((g ^ m)⁻¹ * z.out.out) = 1
      rw [map_mul, map_inv, map_zpow, hm, inv_mul_cancel]⟩
    have hz : z.out.out = g ^ m * b.val := by
      change _ = g ^ m * ((g ^ m)⁻¹ * z.out.out)
      group
    have hb : (⟨z.out.out⁻¹ * g ^ k z * z.out.out,
        QuotientGroup.out_conj_pow_minimalPeriod_mem H g z.out⟩ : H) =
        b⁻¹ * a z * b := by
      apply Subtype.ext
      change z.out.out⁻¹ * g ^ k z * z.out.out = b.val⁻¹ * g ^ k z * b.val
      rw [hz]
      have hc : Commute (g ^ m) (g ^ k z) := by
        rw [← zpow_natCast]
        exact Commute.zpow_zpow_self g m (k z)
      calc
        _ = b.val⁻¹ * ((g ^ m)⁻¹ * g ^ k z * g ^ m) * b.val := by group
        _ = _ := by rw [mul_assoc (g ^ m)⁻¹, ← hc.eq, inv_mul_cancel_left]
    rw [hb, map_mul, map_mul, map_inv, inv_mul_cancel_comm]
  change (∏ z, q ⟨z.out.out⁻¹ * g ^ k z * z.out.out, _⟩) = q ⟨_, hpow⟩
  calc
    _ = ∏ z, q (a z) := Finset.prod_congr rfl (fun z _ => hab z)
    _ = _ := by
      rw [← Finset.prod_map_toList, ← Function.comp_def q, List.prod_map_hom]
      apply congrArg q
      apply Subtype.ext
      rw [Subgroup.val_list_prod, List.map_map]
      have hlist (l : List (Quotient (orbitRel (Subgroup.zpowers g) (G ⧸ H)))) :
          (l.map fun z => g ^ k z).prod = g ^ (l.map k).sum := by
        induction l with
        | nil => simp only [List.map_nil, List.prod_nil, List.sum_nil, pow_zero]
        | cons z l ih => simp only [List.map_cons, List.prod_cons, ih, List.sum_cons, pow_add]
      rw [show Subtype.val ∘ a = (fun z => g ^ k z) by rfl, hlist, Finset.sum_map_toList]
      exact congrArg (g ^ ·) (Subgroup.index_eq_sum_minimalPeriod H g).symm

end ProCGroups.Abelian
