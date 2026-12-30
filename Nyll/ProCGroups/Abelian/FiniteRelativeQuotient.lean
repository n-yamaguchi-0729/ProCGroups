/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ProCGroups.Abelian.AbelianModPowerDetection
public import Nyll.ProCGroups.Abelian.AbelianModPowerAction
public import Nyll.ProCGroups.ProC.OpenNormalSubgroups.Basic

/-! # A common finite quotient acting on the abelian quotients of the fibres

For a split projection `p : G → D` and an open normal subgroup `U`, let
`H` be the image of `ker p` in `G/U`.  The finite quotient `(G/U)/H` of
`D` acts on `Hᵃᵇ/n`.  Whenever `K → G` has image `ker p` and its composite
to `G/U` detects `Kᵃᵇ/n`, this realizes the conjugation action on `Kᵃᵇ/n`.
-/

@[expose] public noncomputable section

universe u v w

open ProCGroups.ProC

namespace ProCGroups.Abelian

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {D : Type v} [Group D] [TopologicalSpace D]
    (p : G →ₜ* D) (U : OpenNormalSubgroup G)

local notation "pr" => ProC.OpenNormalSubgroup.quotientProj

/-- Image of the geometric kernel in the chosen finite quotient. -/
def relativeKernelImage : Subgroup (G ⧸ (U : Subgroup G)) :=
  p.toMonoidHom.ker.map (pr U).toMonoidHom

instance : (relativeKernelImage p U).Normal :=
  (inferInstance : p.toMonoidHom.ker.Normal).map (pr U).toMonoidHom
    (ProC.OpenNormalSubgroup.quotientProj_surjective U)

/-- The base quotient attached to a quotient of the total group. -/
def relativeBaseQuotient (s : D →ₜ* G) :
    D →ₜ* (G ⧸ (U : Subgroup G)) ⧸ relativeKernelImage p U :=
  let q : G ⧸ (U : Subgroup G) →ₜ* (G ⧸ (U : Subgroup G)) ⧸ relativeKernelImage p U :=
    ⟨QuotientGroup.mk' _, continuous_of_discreteTopology⟩
  q.comp ((pr U).comp s)

/-- Any lift to the total group computes the same element of the base quotient. -/
theorem relativeBaseQuotient_apply (s : D →ₜ* G) (hs : Function.RightInverse s p) (g : G) :
    relativeBaseQuotient p U s (p g) = QuotientGroup.mk' (relativeKernelImage p U) (pr U g) := by
  apply QuotientGroup.eq_iff_div_mem.mpr
  refine ⟨s (p g) / g, ?_, map_div (pr U) _ _⟩
  change p (s (p g) / g) = 1
  rw [map_div, hs (p g), div_self']

/-- The map of the base to the finite acting group is surjective. -/
theorem relativeBaseQuotient_surjective (s : D →ₜ* G) (hs : Function.RightInverse s p) :
    Function.Surjective (relativeBaseQuotient p U s) := by
  intro z
  obtain ⟨a, rfl⟩ := QuotientGroup.mk'_surjective (relativeKernelImage p U) z
  obtain ⟨g, rfl⟩ := ProC.OpenNormalSubgroup.quotientProj_surjective U a
  exact ⟨p g, relativeBaseQuotient_apply p U s hs g⟩

/-- Identify the abelianization modulo `n` of any fibre with a fixed
finite abelian group, compatibly with conjugation by the total group. -/
theorem exists_abelianModPower_equiv_relativeKernelImage (s : D →ₜ* G)
    (hs : Function.RightInverse s p) (n : ℕ)
    {K : Type w} [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
    [CompactSpace K] [T2Space K] [TotallyDisconnectedSpace K]
    (j : K →ₜ* G) (hj : j.toMonoidHom.range = p.toMonoidHom.ker)
    (hu : ∀ x : K, j x ∈ U → abelianModPowerMk K n x = 1) :
    ∃ e : abelianModPower K n ≃* abelianModPower (relativeKernelImage p U) n,
      ∀ (g : G) (x y : K), j y = g * j x * g⁻¹ →
        e (abelianModPowerMk K n y) =
          quotientConjugationAbelianModPower (relativeKernelImage p U) n
            (relativeBaseQuotient p U s (p g)) (e (abelianModPowerMk K n x)) := by
  let H := relativeKernelImage p U
  have hmem (x : K) : pr U (j x) ∈ H :=
    ⟨j x, hj ▸ (show j x ∈ j.toMonoidHom.range from ⟨x, rfl⟩), rfl⟩
  let a : K →ₜ* H :=
    ⟨((pr U).comp j).toMonoidHom.codRestrict H hmem,
      ((pr U).continuous.comp j.continuous).subtype_mk hmem⟩
  have ha : Function.Surjective a := by
    rintro ⟨z, g, hg, rfl⟩
    rw [← hj] at hg
    obtain ⟨x, rfl⟩ := hg
    exact ⟨x, rfl⟩
  have hbij : Function.Bijective (abelianModPowerMap n a) := by
    refine bijective_abelianModPowerMap_of_finite_quotients.{w, 0, u} n a ha ?_
    intro x hx A _ _ _ _ hA χ
    have hU : j x ∈ U :=
      ProC.OpenNormalSubgroup.quotientProj_eq_one_iff.mp (congrArg Subtype.val hx)
    exact map_eq_one_of_abelianModPowerMk_eq_one n x (hu x hU) χ (fun _ ↦ hA _)
  refine ⟨MulEquiv.ofBijective (abelianModPowerMap n a) hbij, ?_⟩
  intro g x y he
  rw [relativeBaseQuotient_apply p U s hs]
  change abelianModPowerMk H n (a y) =
    quotientConjugationAbelianModPower H n _ (abelianModPowerMk H n (a x))
  rw [quotientConjugationAbelianModPower_mk]
  apply congrArg (abelianModPowerMk H n)
  apply Subtype.ext
  change pr U (j y) = pr U g * pr U (j x) * (pr U g)⁻¹
  rw [he, map_mul, map_mul, map_inv]

end ProCGroups.Abelian
