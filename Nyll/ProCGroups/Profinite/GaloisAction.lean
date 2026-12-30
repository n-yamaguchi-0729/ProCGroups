/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.FieldTheory.Galois.Infinite
public import Mathlib.Topology.Algebra.OpenSubgroup

/-!
# Compact groups acting on a discrete field

For a compact group acting on a field with open stabilizers, every orbit
gives a separable polynomial over the fixed field. The extension is Galois,
and a faithful action identifies the acting group with the full Galois
group equipped with its Krull topology.

This is the field-theoretic part of the proof of Ribes–Zalesskii,
*Profinite Groups*, Theorem 2.11.5.
-/

@[expose] public noncomputable section

open MulAction Polynomial Filter
open scoped Topology

namespace ProCGroups

variable (G K : Type*) [Group G] [Field K] [MulSemiringAction G K]

/-- The polynomial of a finite orbit descends to the fixed field, has
the given element as a root and splits with no repeated roots. -/
theorem exists_separable_orbit_polynomial (x : K) [Finite (G ⧸ stabilizer G x)] :
    ∃ f : (FixedPoints.subfield G K)[X], f.Monic ∧ aeval x f = 0 ∧
      f.Separable ∧ (f.map (algebraMap (FixedPoints.subfield G K) K)).Splits := by
  classical
  let := Fintype.ofFinite (G ⧸ stabilizer G x)
  let p : K[X] := ∏ t, (X - C (ofQuotientStabilizer G x t))
  have hp (g : G) : g • p = p := by
    unfold p
    exact Finset.smul_prod'.trans <|
      Fintype.prod_bijective _ (MulAction.bijective g) _ _ fun t ↦ by
        rw [ofQuotientStabilizer_smul, smul_sub, smul_X, smul_C]
  let L := FixedPoints.subfield G K
  have hc : (↑p.coeffs : Set K) ⊆ L.toSubring := by
    intro a ha g
    obtain ⟨n, _, rfl⟩ := mem_coeffs_iff.mp ha
    rw [← AddMonoidAlgebra.coeff_smul_apply, hp]
  let f : L[X] := p.toSubring L.toSubring hc
  have hmap : f.map (algebraMap L K) = p := map_toSubring p L.toSubring hc
  refine ⟨f, (monic_toSubring _ _ _).mpr (monic_prod_of_monic _ _ fun _ _ ↦ monic_X_sub_C _),
    ?_, ?_, ?_⟩
  · rw [aeval_def, eval₂_eq_eval_map, hmap]
    unfold p
    rw [eval_prod]
    exact Finset.prod_eq_zero (Finset.mem_univ (QuotientGroup.mk 1)) (by
      simp only [ofQuotientStabilizer_mk, one_smul, eval_sub, eval_X, eval_C, sub_self])
  · rw [← separable_map (algebraMap L K), hmap]
    exact separable_prod_X_sub_C_iff.mpr (injective_ofQuotientStabilizer G x)
  · rw [hmap]
    exact Splits.prod fun _ _ ↦ Splits.X_sub_C _

/-- A group of field automorphisms with finite orbits has a Galois fixed field extension. -/
theorem isGalois_fixedField_of_finite_orbits
    (h : ∀ x : K, Finite (G ⧸ stabilizer G x)) :
    IsGalois (FixedPoints.subfield G K) K := by
  let L := FixedPoints.subfield G K
  have aux (x : K) : IsIntegral L x ∧ IsSeparable L x ∧
      ((minpoly L x).map (algebraMap L K)).Splits := by
    have := h x
    obtain ⟨f, hm, hx, hs, ht⟩ := exists_separable_orbit_polynomial G K x
    have hd : minpoly L x ∣ f := minpoly.dvd L x hx
    exact ⟨⟨f, hm, hx⟩, hs.of_dvd hd, ht.of_dvd (map_ne_zero hm.ne_zero)
      (map_dvd (algebraMap L K) hd)⟩
  exact { to_isSeparable := ⟨fun x ↦ (aux x).2.1⟩
          to_normal := { isAlgebraic := fun x ↦ (aux x).1.isAlgebraic
                         splits' := fun x ↦ (aux x).2.2 } }

variable [TopologicalSpace G] [IsTopologicalGroup G]

/-- Open stabilizers of individual field elements suffice for Krull continuity. -/
theorem continuous_toAlgAut_of_open_stabilizers
    (h : ∀ x : K, IsOpen (stabilizer G x : Set G)) :
    Continuous (MulSemiringAction.toAlgAut G (FixedPoints.subfield G K) K) := by
  let L := FixedPoints.subfield G K
  let f := MulSemiringAction.toAlgAut G L K
  apply continuous_of_tendsto_nhds_one f
  intro s hs
  change f ⁻¹' s ∈ 𝓝 (1 : G)
  obtain ⟨E, hE, hsub⟩ := (krullTopology_mem_nhds_one_iff L K s).mp hs
  let b := Module.finBasis L E
  have hopen := isOpen_iInter_of_finite fun i ↦ h (b i)
  refine mem_of_superset (hopen.mem_nhds (Set.mem_iInter.mpr fun i ↦
    (stabilizer G (b i : K)).one_mem)) ?_
  intro g hg
  apply hsub
  apply (IntermediateField.mem_fixingSubgroup_iff E (f g)).mpr
  have heq : (f g).toLinearMap.comp E.val.toLinearMap = E.val.toLinearMap :=
    b.ext fun i ↦ Set.mem_iInter.mp hg i
  exact fun y hy ↦ LinearMap.congr_fun heq (⟨y, hy⟩ : E)

variable [CompactSpace G]

/-- The fixed field of a compact group of automorphisms with open stabilizers. -/
theorem isGalois_fixedField_of_open_stabilizers
    (h : ∀ x : K, IsOpen (stabilizer G x : Set G)) :
    IsGalois (FixedPoints.subfield G K) K :=
  isGalois_fixedField_of_finite_orbits G K fun x ↦
    (stabilizer G x).quotient_finite_of_isOpen (h x)

/-- A faithful compact group acting with open stabilizers is topologically
isomorphic to the Galois group over its fixed field. -/
def galoisEquivOfOpenStabilizers [FaithfulSMul G K]
    (h : ∀ x : K, IsOpen (stabilizer G x : Set G)) :
    G ≃ₜ* Gal(K/(FixedPoints.subfield G K)) := by
  let L := FixedPoints.subfield G K
  have : IsGalois L K := isGalois_fixedField_of_open_stabilizers G K h
  let f := MulSemiringAction.toAlgAut G L K
  have hf : Continuous f := continuous_toAlgAut_of_open_stabilizers G K h
  have : T2Space Gal(K/L) := krullTopology_t2
  let H : ClosedSubgroup Gal(K/L) := ⟨f.range, isCompact_range hf |>.isClosed⟩
  have hfix : IntermediateField.fixedField H.toSubgroup = ⊥ := by
    apply bot_unique
    intro x hx
    refine IntermediateField.mem_bot.mpr ⟨⟨x, ?_⟩, rfl⟩
    exact fun g ↦ (IntermediateField.mem_fixedField_iff _ _).mp hx (f g) ⟨g, rfl⟩
  have he : H.toSubgroup = ⊤ := by
    rw [← InfiniteGalois.fixingSubgroup_fixedField H, hfix, IntermediateField.fixingSubgroup_bot]
  have hinj : Function.Injective f :=
    fun _ _ heq ↦ eq_of_smul_eq_smul fun x ↦ DFunLike.congr_fun heq x
  let e := MulEquiv.ofBijective f ⟨hinj, MonoidHom.range_eq_top.mp he⟩
  exact ⟨e, hf, (Continuous.homeoOfEquivCompactToT2 (f := e.toEquiv) hf).continuous_invFun⟩

end ProCGroups
