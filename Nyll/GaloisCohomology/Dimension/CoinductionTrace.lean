/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.GaloisCohomology.Dimension.CoinductionUnit
public import Nyll.GaloisCohomology.Dimension.Multiplication

/-!
# A coefficient trace for continuous coinduction

For an open subgroup of finite index the trace sums the values on
cosets after transporting them back to the ambient module. On orbit
maps each summand recovers the original vector.
-/

@[expose] public section

noncomputable section
universe u
open CategoryTheory ContRepresentation

namespace TopRep

attribute [local instance] TopRep.integralModuleOfRepresentation

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

variable (H : Subgroup G) (A : TopRep.{u} ℤ G)

/-- The contribution of one left coset to the coefficient trace. -/
def coinductionCoordinate : G ⧸ H → (coinducedRestriction H A →L[ℤ] A) :=
  Quotient.lift (fun g ↦ (A.ρ g).comp (subgroupCoinducedValue H (res H.subtype A) g⁻¹))
    (fun g k h ↦ by
      apply ContinuousLinearMap.ext
      intro v
      let s : H := ⟨g⁻¹ * k, QuotientGroup.leftRel_apply.mp h⟩
      have hk : g * (s : G) = k := mul_inv_cancel_left g k
      have he : (s : G) * k⁻¹ = g⁻¹ := by
        change g⁻¹ * k * k⁻¹ = _
        rw [mul_inv_cancel_right]
      have hv : v.val ((s : G) * k⁻¹) = A.ρ (s : G) (v.val k⁻¹) := v.property s k⁻¹
      change A.ρ g (v.val g⁻¹) = A.ρ k (v.val k⁻¹)
      rw [he] at hv
      rw [hv]
      have hm := congrArg (fun t : A →L[ℤ] A ↦ t (v.val k⁻¹)) (map_mul A.ρ g (s : G))
      rw [hk] at hm
      exact hm.symm)

/-- Translation permutes the coset contributions and acts on the values. -/
theorem coinductionCoordinate_action (g : G) (v : coinducedRestriction H A) (q : G ⧸ H) :
    coinductionCoordinate H A (g • q) ((coinducedRestriction H A).ρ g v) =
      A.ρ g (coinductionCoordinate H A q v) := by
  induction q using Quotient.inductionOn with
  | h k =>
    change A.ρ (g * k) (v.val ((g * k)⁻¹ * g)) = A.ρ g (A.ρ k (v.val k⁻¹))
    rw [mul_inv_rev, inv_mul_cancel_right]
    exact congrArg (fun t : A →L[ℤ] A ↦ t (v.val k⁻¹)) (map_mul A.ρ g k)

/-- The coordinate of an orbit map is constant over all cosets. -/
theorem coinductionCoordinate_unit [DiscreteTopology A]
    (hA : Continuous (fun t : G × A ↦ A.ρ t.1 t.2)) (a : A) (q : G ⧸ H) :
    coinductionCoordinate H A q (coinductionUnit H A hA a) = a := by
  induction q using Quotient.inductionOn with
  | h g =>
    change A.ρ g (A.ρ g⁻¹ a) = a
    have hm := congrArg (fun t : A →L[ℤ] A ↦ t a) (map_mul A.ρ g g⁻¹)
    rw [mul_inv_cancel, map_one] at hm
    exact hm.symm

variable [H.FiniteIndex]

/-- Sum of the coset contributions as a morphism of topological representations. -/
def coinductionTrace : coinducedRestriction H A ⟶ A := by
  classical
  let : Fintype (G ⧸ H) := Subgroup.fintypeQuotientOfFiniteIndex
  let t : ContIntertwiningMap (coinducedRestriction H A).ρ A.ρ :=
    { toContinuousLinearMap := ∑ q, coinductionCoordinate H A q
      isIntertwining' := fun g ↦ by
        apply ContinuousLinearMap.ext
        intro v
        simp only [ContinuousLinearMap.comp_apply, sum_apply,
          map_sum]
        exact ((Equiv.sum_comp (MulAction.toPerm g : Equiv.Perm (G ⧸ H))
          (fun q ↦ coinductionCoordinate H A q ((coinducedRestriction H A).ρ g v))).symm).trans
            (Finset.sum_congr rfl fun q _ ↦ coinductionCoordinate_action H A g v q) }
  exact ConcreteCategory.ofHom (C := TopRep ℤ G) t

/-- Evaluation of the coefficient trace. -/
theorem coinductionTrace_apply [inst : Fintype (G ⧸ H)] (v : coinducedRestriction H A) :
    coinductionTrace H A v = ∑ q, coinductionCoordinate H A q v := by
  classical
  have h : inst = Subgroup.fintypeQuotientOfFiniteIndex := Subsingleton.elim _ _
  subst inst
  let : Fintype (G ⧸ H) := Subgroup.fintypeQuotientOfFiniteIndex
  change (∑ q, coinductionCoordinate H A q) v = _
  rw [sum_apply]

/-- Restriction followed by the trace on coefficients is multiplication by the index. -/
theorem coinductionUnit_trace [DiscreteTopology A]
    (hA : Continuous (fun t : G × A ↦ A.ρ t.1 t.2)) :
    coinductionUnit H A hA ≫ coinductionTrace H A = H.index • (𝟙 A : A ⟶ A) := by
  let : Fintype (G ⧸ H) := Subgroup.fintypeQuotientOfFiniteIndex
  apply ConcreteCategory.hom_ext
  intro a
  change coinductionTrace H A (coinductionUnit H A hA a) = _
  rw [coinductionTrace_apply, ContinuousCohomology.nsmul_id_apply]
  simp only [coinductionCoordinate_unit, Finset.sum_const, Finset.card_univ,
    ← Nat.card_eq_fintype_card, ← Subgroup.index_eq_card]

end TopRep
