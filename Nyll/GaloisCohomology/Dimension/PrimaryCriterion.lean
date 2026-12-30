/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.GaloisCohomology.Dimension.FiniteCriterion

/-!
# Testing dimension on p-primary coefficients

A discrete p-primary module need not have bounded exponent. A cohomology
class nevertheless has p-power order because it comes from finite
coefficients. This proves Ribes–Zalesskii, Proposition 7.1.4 (a)–(b).
-/

@[expose] public section

noncomputable section
universe u
open CategoryTheory TopRep AddCommGroup

namespace ContinuousCohomology

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

variable {p : ℕ}

/-- Primary torsion pulls back along an injection. -/
theorem primaryComponent_eq_top_of_injective {M N : Type*} [AddCommGroup M] [AddCommGroup N]
    (j : M →+ N) (hj : Function.Injective j) (h : primaryComponent N p = ⊤) :
    primaryComponent M p = ⊤ := by
  apply (AddSubgroup.eq_top_iff' _).mpr
  intro m
  obtain ⟨r, hr⟩ := mem_primaryComponent.mp ((AddSubgroup.eq_top_iff' _).mp h (j m))
  exact mem_primaryComponent.mpr ⟨r, hj (by rw [map_nsmul, hr, map_zero])⟩

/-- A finite p-primary group has bounded p-power exponent. -/
theorem exists_primary_exponent {M : Type*} [AddCommGroup M] [Finite M]
    (h : primaryComponent M p = ⊤) : ∃ r : ℕ, ∀ m : M, p ^ r • m = 0 := by
  classical
  let : Fintype M := Fintype.ofFinite M
  have he (m : M) := mem_primaryComponent.mp ((AddSubgroup.eq_top_iff' _).mp h m)
  choose e he using he
  refine ⟨Finset.univ.sup e, fun m ↦ ?_⟩
  have hle := Finset.le_sup (f := e) (Finset.mem_univ m)
  obtain ⟨k, hk⟩ := pow_dvd_pow p hle
  rw [hk, mul_comm, mul_smul, he, smul_zero]

variable [CompactSpace G]

/-- Continuous cohomology of a discrete p-primary module is again p-primary. -/
theorem primaryComponent_cohomology_eq_top (hp : 0 < p)
    (A : TopRep.{u} ℤ G) [DiscreteTopology A]
    (hA : Continuous (fun t : G × A ↦ A.ρ t.1 t.2)) (ht : primaryComponent A p = ⊤)
    (i : ℕ) : primaryComponent (continuousCohomology i A) p = ⊤ := by
  apply (AddSubgroup.eq_top_iff' _).mpr
  intro x
  obtain ⟨B, j, hfin, _, _, hj, y, rfl⟩ :=
    exists_finite_preimage hA (isAddTorsion_of_primary hp ht) i x
  let : Module ℤ B := B.hV2
  let : Module ℤ A := A.hV2
  obtain ⟨r, hr⟩ := exists_primary_exponent
    (primaryComponent_eq_top_of_injective j.hom.toContinuousLinearMap.toLinearMap.toAddMonoidHom
      hj ht)
  have hy := nsmul_continuousCohomology_eq_zero_of_coefficients B (p ^ r) hr i y
  let φ := map (ContinuousMonoidHom.id G) j i
  exact mem_primaryComponent.mpr ⟨r, (map_nsmul φ.hom (p ^ r) y).symm.trans
    ((congrArg φ hy).trans (map_zero φ.hom))⟩

/-- Vanishing on p-primary modules is equivalent to a bound on p-dimension. -/
theorem pDimension_le_iff_primary (hp : p.Prime) (d : ℕ∞) :
    pDimension G p ≤ d ↔ ∀ i : ℕ, d < i → ∀ (A : TopRep.{u} ℤ G) [DiscreteTopology A],
      Continuous (fun t : G × A ↦ A.ρ t.1 t.2) → primaryComponent A p = ⊤ →
      ∀ x : continuousCohomology i A, x = 0 := by
  constructor
  · intro hd i hi A _ hA ht
    exact eq_zero_of_primary_vanishing (primaryComponent_cohomology_eq_top hp.pos A hA ht i)
      ((pDimension_le_iff G p _).mp hd i hi A hA (isAddTorsion_of_primary hp.pos ht))
  · intro h
    exact (pDimension_le_iff_vanishesOnExponent hp d).mpr fun i hi A _ hA he ↦
      h i hi A hA (primaryComponent_eq_top_of_annihilator he)

end ContinuousCohomology
