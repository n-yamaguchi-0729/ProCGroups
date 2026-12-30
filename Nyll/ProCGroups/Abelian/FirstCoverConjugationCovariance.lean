/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.Abelian.FirstCoverCovariance
public import Nyll.ProCGroups.Abelian.TopologicalAbelianizationFunctoriality

/-!
# Original conjugation on finite constant-cover abelianizations

The same first-quotient isomorphism that gives the original transfer square
also intertwines conjugation on every actual arithmetic preimage cover.
The proof uses original group representatives throughout.

On the abelianization of a normal subgroup, conjugation depends only on
the ambient quotient class. Consequently independently chosen original
arithmetic lifts with the same marking give the same deck operator. No
compatibility of chosen lifts is added to the marked isomorphism.
-/

@[expose] public section

noncomputable section

namespace ProCGroups.Abelian

universe u v

section NormalSubgroups

variable {P : Type u} [Group P] [TopologicalSpace P] [IsTopologicalGroup P]
  (N : Subgroup P) [N.Normal]

/-- Original normal-subgroup conjugation on the full topological
abelianization depends only on the original ambient quotient class. -/
theorem topologicalAbelianization_conjNormal_eq_of_quotient_eq
    (g h : P) (hclass : (g : P ⧸ N) = (h : P ⧸ N)) :
    TopologicalAbelianization.congr (Subgroup.conjNormalContinuousMulEquiv N g) =
      TopologicalAbelianization.congr (Subgroup.conjNormalContinuousMulEquiv N h) := by
  apply ContinuousMulEquiv.ext
  intro a
  obtain ⟨x, rfl⟩ := TopologicalAbelianization.surjective_mk N a
  have heq := congrArg
    (fun q : P ⧸ N => quotientConjugationTopologicalAbelianizationMap N q
      (TopologicalAbelianization.mk N x)) hclass
  change TopologicalAbelianization.mk N (MulAut.conjNormal g x) =
    TopologicalAbelianization.mk N (MulAut.conjNormal h x) at heq
  exact heq

end NormalSubgroups

section MarkedFirst

variable {P Q : Type u}
  [Group P] [TopologicalSpace P] [IsTopologicalGroup P] [CompactSpace P] [T2Space P]
  [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] [CompactSpace Q] [T2Space Q]
  {Γ : Type v} [Group Γ] [TopologicalSpace Γ]
  (π : P →ₜ* Γ) (π' : Q →ₜ* Γ)
  [CompactSpace π.toMonoidHom.ker] [CompactSpace π'.toMonoidHom.ker]
  (e : ArithmeticFirstQuotient π.toMonoidHom.ker ≃ₜ*
    ArithmeticFirstQuotient π'.toMonoidHom.ker)
  (he : ∀ x, arithmeticFirstProjection π' (e x) = arithmeticFirstProjection π x)
  (U : OpenNormalSubgroup Γ)

local notation "N" => OpenSubgroup.toSubgroup
  (OpenNormalSubgroup.toOpenSubgroup (arithmeticPreimageCover π U))
local notation "M" => OpenSubgroup.toSubgroup
  (OpenNormalSubgroup.toOpenSubgroup (arithmeticPreimageCover π' U))
local notation "α" => arithmeticPreimageCoverAbelianEquivOfFirst π π' e he U

/-- Literal agreement in the original first quotient intertwines the
original conjugation operators on the actual constant-cover abelianizations. -/
theorem arithmeticPreimageCoverAbelianEquivOfFirst_conjugation_of_first_eq
    (g : P) (h : Q)
    (hfirst : e (arithmeticFirstMk π.toMonoidHom.ker g) =
      arithmeticFirstMk π'.toMonoidHom.ker h)
    (a : TopologicalAbelianization N) :
    α (TopologicalAbelianization.congr (Subgroup.conjNormalContinuousMulEquiv N g) a) =
      TopologicalAbelianization.congr (Subgroup.conjNormalContinuousMulEquiv M h) (α a) := by
  obtain ⟨x, rfl⟩ := TopologicalAbelianization.surjective_mk N a
  let z := arithmeticPreimageFirstCoverEquiv π π' e he U
    (arithmeticFirstCoverMap π.toMonoidHom.ker (arithmeticPreimageCover π U)
      (ker_le_arithmeticPreimageCover π U) x)
  obtain ⟨y, hy⟩ := arithmeticFirstCoverMap_surjective π'.toMonoidHom.ker
    (arithmeticPreimageCover π' U) (ker_le_arithmeticPreimageCover π' U) z
  have hxy : e (arithmeticFirstMk π.toMonoidHom.ker x.val) =
      arithmeticFirstMk π'.toMonoidHom.ker y.val :=
    (congrArg Subtype.val hy).symm
  have hconj : e (arithmeticFirstMk π.toMonoidHom.ker (MulAut.conjNormal g x).val) =
      arithmeticFirstMk π'.toMonoidHom.ker (MulAut.conjNormal h y).val := by
    change e (arithmeticFirstMk π.toMonoidHom.ker (g * x.val * g⁻¹)) =
      arithmeticFirstMk π'.toMonoidHom.ker (h * y.val * h⁻¹)
    simp only [map_mul, map_inv, hfirst, hxy]
  rw [TopologicalAbelianization.congr_apply_mk,
    Subgroup.conjNormalContinuousMulEquiv_apply,
    arithmeticPreimageCoverAbelianEquivOfFirst_mk_of_first_eq π π' e he U
      (MulAut.conjNormal g x) (MulAut.conjNormal h y) hconj,
    arithmeticPreimageCoverAbelianEquivOfFirst_mk_of_first_eq π π' e he U x y hxy,
    TopologicalAbelianization.congr_apply_mk,
    Subgroup.conjNormalContinuousMulEquiv_apply]

/-- The same marked first isomorphism intertwines independently chosen
original lifts of the same arithmetic element. The discrepancy of lifts
is inner inside the actual covering subgroup and disappears only after
its original abelianization. -/
theorem arithmeticPreimageCoverAbelianEquivOfFirst_conjugation
    (g : P) (h : Q) (harith : π' h = π g)
    (a : TopologicalAbelianization N) :
    α (TopologicalAbelianization.congr (Subgroup.conjNormalContinuousMulEquiv N g) a) =
      TopologicalAbelianization.congr (Subgroup.conjNormalContinuousMulEquiv M h) (α a) := by
  obtain ⟨b, hb⟩ := QuotientGroup.mk'_surjective (arithmeticFirstKernel π'.toMonoidHom.ker)
    (e (arithmeticFirstMk π.toMonoidHom.ker g))
  have hbfirst : e (arithmeticFirstMk π.toMonoidHom.ker g) =
      arithmeticFirstMk π'.toMonoidHom.ker b := hb.symm
  have hbarith : π' b = π g := by
    have h := congrArg (arithmeticFirstProjection π') hbfirst
    rw [he, arithmeticFirstProjection_apply_mk, arithmeticFirstProjection_apply_mk] at h
    exact h.symm
  have hclass : (b : Q ⧸ M) = (h : Q ⧸ M) := by
    apply QuotientGroup.eq.mpr
    change π' (b⁻¹ * h) ∈ U
    rw [map_mul, map_inv, hbarith, harith, inv_mul_cancel]
    exact U.one_mem
  rw [arithmeticPreimageCoverAbelianEquivOfFirst_conjugation_of_first_eq
    π π' e he U g b hbfirst,
    topologicalAbelianization_conjNormal_eq_of_quotient_eq M b h hclass]

end MarkedFirst

end ProCGroups.Abelian
