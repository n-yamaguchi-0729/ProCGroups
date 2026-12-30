/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.Abelian.FiniteQuotientDescent
public import Nyll.ProCGroups.Abelian.FirstAbelianCovers
public import Nyll.ProCGroups.Abelian.MaximalAbelianProSigma
public import Nyll.ProCGroups.Abelian.SigmaMixedQuotient
public import Nyll.ProCGroups.ProC.Subgroups.Closed

/-! # The kernel over the full arithmetic first quotient is pro-Σ -/

public section

noncomputable section

namespace ProCGroups.Abelian.MixedAbelianProSigma

open ProC

universe u

variable {P : Type u} [Group P] [TopologicalSpace P] [IsTopologicalGroup P] [T2Space P]
  (D : Subgroup P) [D.Normal] [CompactSpace D] [TotallyDisconnectedSpace D]
  (sigma : Set ℕ)

/-- The projection retaining the entire first layer has pro-Σ kernel.
The full first layer itself need not be pro-Σ. -/
theorem firstProjection_ker_hasOpenNormalBasisInClass :
    HasOpenNormalBasisInClass (FiniteGroupClass.sigmaGroup sigma)
      (firstProjection D sigma).toMonoidHom.ker := by
  let L := Subgroup.closedCommutator D
  have : CompactSpace L :=
    (Subgroup.isClosed_closedCommutator D).isClosedEmbedding_subtypeVal.compactSpace
  let K := (firstProjection D sigma).toMonoidHom.ker
  have hmem (d : L) : arithmeticMk sigma D d.val.val ∈ K := by
    change arithmeticFirstMk D d.val.val = 1
    exact (QuotientGroup.eq_one_iff (N := arithmeticFirstKernel D) d.val.val).mpr
      ⟨d.val, d.property, rfl⟩
  let f : L →ₜ* K :=
    { toFun := fun d => ⟨arithmeticMk sigma D d.val.val, hmem d⟩
      map_one' := Subtype.ext (map_one (arithmeticMk sigma D))
      map_mul' := fun a b => Subtype.ext (map_mul (arithmeticMk sigma D) a.val.val b.val.val)
      continuous_toFun := ((arithmeticMk sigma D).continuous.comp
        (continuous_subtypeVal.comp continuous_subtypeVal)).subtype_mk hmem }
  have hf : Function.Surjective f := by
    rintro ⟨y, hy⟩
    obtain ⟨x, rfl⟩ := QuotientGroup.mk'_surjective (arithmeticKernel sigma D) y
    have hx : x ∈ arithmeticFirstKernel D :=
      (QuotientGroup.eq_one_iff (N := arithmeticFirstKernel D) x).mp hy
    obtain ⟨d, hd, rfl⟩ := hx
    exact ⟨⟨d, hd⟩, rfl⟩
  let q := AbelianProSigmaQuotient.mk sigma L
  have hker : q.toMonoidHom.ker ≤ f.toMonoidHom.ker := by
    intro d hd
    have hres : d ∈ derivedResidual sigma D :=
      (QuotientGroup.eq_one_iff
        (N := proCResidualCore (FiniteGroupClass.sigmaGroup sigma)
          (TopologicalAbelianization L)) (TopologicalAbelianization.mk L d)).mp hd
    apply Subtype.ext
    exact (QuotientGroup.eq_one_iff (N := arithmeticKernel sigma D) d.val.val).mpr
      ⟨d.val, ⟨d, hres, rfl⟩, rfl⟩
  obtain ⟨g, hg, -⟩ := existsUnique_continuous_factor_of_ker_le q
    (AbelianProSigmaQuotient.surjective_mk sigma L) f hker
  apply HasOpenNormalBasisInClass.of_surjective (FiniteGroupClass.sigmaGroup_formation sigma)
    (AbelianProSigmaQuotient.hasOpenNormalBasisInClass sigma L) g
  intro y
  obtain ⟨d, rfl⟩ := hf y
  exact ⟨q d, DFunLike.congr_fun hg d⟩

end ProCGroups.Abelian.MixedAbelianProSigma
