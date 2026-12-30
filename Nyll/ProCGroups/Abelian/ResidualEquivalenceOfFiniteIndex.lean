/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.Abelian.PrimeToPowerQuotient
public import Nyll.ProCGroups.ProC.MaximalQuotients.ResidualFiniteDescent
public import Nyll.ProCGroups.Topologies.ContinuousMulEquiv

/-! # Prime-to-index maps on residual quotients of profinite abelian groups -/

public section

noncomputable section

namespace ProCGroups.ProC

universe u

variable {C : FiniteGroupClass.{u}}
variable {A B : Type u} [CommGroup A] [CommGroup B]
  [TopologicalSpace A] [TopologicalSpace B] [IsTopologicalGroup A] [IsTopologicalGroup B]
  [CompactSpace A] [T2Space A] [TotallyDisconnectedSpace A]
  [CompactSpace B] [T2Space B] [TotallyDisconnectedSpace B]

omit [IsTopologicalGroup A] [T2Space A] [TotallyDisconnectedSpace A]
  [CompactSpace B] [TotallyDisconnectedSpace B] in
/-- An embedding between compact Hausdorff abelian groups admits a map back
whose two composites are the power of the index. -/
theorem exists_reversePower_of_injective
    (f : A →ₜ* B) (hf : Function.Injective f) (d : ℕ) (hIndex : f.toMonoidHom.range.index = d) :
    ∃ g : B →ₜ* A, (∀ a, g (f a) = a ^ d) ∧ (∀ b, f (g b) = b ^ d) := by
  let R := f.toMonoidHom.range
  let e : A ≃ₜ* R := ProCGroups.ContinuousMulEquiv.ofBijectiveCompactToT2
    f.toMonoidHom.rangeRestrict (f.continuous.subtype_mk _)
    ⟨fun _ _ h => hf (congrArg Subtype.val h), f.toMonoidHom.rangeRestrict_surjective⟩
  have hPow (b : B) : b ^ d ∈ R := by
    apply (QuotientGroup.eq_one_iff (N := R) (b ^ d)).mp
    change QuotientGroup.mk' R (b ^ d) = 1
    have hCard : Nat.card (B ⧸ R) = d := hIndex
    rw [map_pow, ← hCard]
    exact pow_card_eq_one'
  let p : B →ₜ* R :=
    { toMonoidHom := (powMonoidHom d).codRestrict R hPow
      continuous_toFun := (continuous_id.pow d).subtype_mk hPow }
  refine ⟨(ContinuousMonoidHom.ofClass e.symm).comp p, ?_, ?_⟩
  · intro a
    apply e.injective
    change e (e.symm (p (f a))) = e (a ^ d)
    rw [e.apply_symm_apply]
    exact Subtype.ext (map_pow f a d).symm
  · intro b
    exact congrArg Subtype.val (e.apply_symm_apply (p b))

section Power

variable {Q : Type u} [CommGroup Q] [TopologicalSpace Q] [IsTopologicalGroup Q]
  [CompactSpace Q] [T2Space Q] [TotallyDisconnectedSpace Q]

private theorem pow_bijective_of_coprime_card (hC : FiniteGroupClass.Formation C)
    (hQ : HasOpenNormalBasisInClass C Q) (d : ℕ)
    (hCard : ∀ {J : Type u} [Group J], C J → (Nat.card J).Coprime d) :
    Function.Bijective (fun x : Q => x ^ d) := by
  constructor
  · intro x y h
    apply hQ.eq_of_forall_openNormalSubgroupInClass_quotient_eq
    intro U
    let : Finite (Q ⧸ (U.val : Subgroup Q)) := C.finite_of_mem U.property
    apply (hCard U.property).pow_left_bijective.injective
    simpa only [map_pow] using congrArg (QuotientGroup.mk' (U.val : Subgroup Q)) h
  · intro y
    let R := (powMonoidHom (α := Q) d).range
    have hR : IsClosed (R : Set Q) := isClosed_powMonoidHom_range_of_compact Q d
    suffices y ∈ R from this
    apply (mem_closed_iff_forall_openNormal_quotient hR).mpr
    intro U
    let π := QuotientGroup.mk' (U : Subgroup Q)
    let : Finite (Q ⧸ (U : Subgroup Q)) := C.finite_of_mem (hQ.quotient_mem hC U)
    obtain ⟨t, ht⟩ := (hCard (hQ.quotient_mem hC U)).pow_left_bijective.surjective (π y)
    obtain ⟨x, rfl⟩ := QuotientGroup.mk'_surjective (U : Subgroup Q) t
    refine ⟨x ^ d, ⟨x, rfl⟩, ?_⟩
    rw [map_pow]
    exact ht

end Power

attribute [local instance] proCResidualCore_isClosed

/-- A finite-index embedding induces a bijective map on the residual quotients
whose finite groups have cardinality prime to that index. -/
theorem residualQuotientMap_bijective_of_coprime_index
    (hC : FiniteGroupClass.Formation C) (hHer : FiniteGroupClass.Hereditary C)
    (f : A →ₜ* B) (hf : Function.Injective f) (d : ℕ) (hIndex : f.toMonoidHom.range.index = d)
    (hCard : ∀ {J : Type u} [Group J], C J → (Nat.card J).Coprime d) :
    Function.Bijective (residualQuotientMap hHer f) := by
  obtain ⟨g, hgA, hgB⟩ := exists_reversePower_of_injective f hf d hIndex
  let F := residualQuotientMap hHer f
  let G := residualQuotientMap hHer g
  have hA (a : A ⧸ proCResidualCore C A) : G (F a) = a ^ d := by
    obtain ⟨x, rfl⟩ := QuotientGroup.mk'_surjective (proCResidualCore C A) a
    rw [residualQuotientMap_apply_mk, residualQuotientMap_apply_mk, hgA, map_pow]
  have hB (b : B ⧸ proCResidualCore C B) : F (G b) = b ^ d := by
    obtain ⟨x, rfl⟩ := QuotientGroup.mk'_surjective (proCResidualCore C B) b
    rw [residualQuotientMap_apply_mk, residualQuotientMap_apply_mk, hgB, map_pow]
  let : TotallyDisconnectedSpace (A ⧸ proCResidualCore C A) :=
    ProCGroups.totallyDisconnectedSpace_quotient_closedNormal _ (proCResidualCore_isClosed C A)
  let : TotallyDisconnectedSpace (B ⧸ proCResidualCore C B) :=
    ProCGroups.totallyDisconnectedSpace_quotient_closedNormal _ (proCResidualCore_isClosed C B)
  have hPowerA := pow_bijective_of_coprime_card hC
    (proCResidualCoreQuotient_hasOpenNormalBasisInClass (G := A) hC) d hCard
  have hPowerB := pow_bijective_of_coprime_card hC
    (proCResidualCoreQuotient_hasOpenNormalBasisInClass (G := B) hC) d hCard
  constructor
  · intro a b h
    exact hPowerA.injective ((hA a).symm.trans ((congrArg G h).trans (hA b)))
  · intro b
    obtain ⟨y, hy⟩ := hPowerB.surjective b
    exact ⟨G y, (hB y).trans hy⟩

end ProCGroups.ProC
