/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729).
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.Abelian.AbelianProPModule

/-!
# Actual quotient ranks are invariant under continuous group equivalence

The maps are the original quotient maps and the canonical p-adic actions.
-/

@[expose] public section

noncomputable section

namespace ProCGroups.Abelian.AbelianProPQuotient

universe u

variable (p : ℕ) [Fact p.Prime]
    {G H : Type u} [Group G] [Group H]
    [TopologicalSpace G] [TopologicalSpace H]
    [IsTopologicalGroup G] [IsTopologicalGroup H]
    [CompactSpace G] [CompactSpace H] [T2Space G] [T2Space H]
    [TotallyDisconnectedSpace G] [TotallyDisconnectedSpace H]

/-- The actual maximal abelian pro-p quotients of continuously equivalent groups
are linearly equivalent for their canonical p-adic actions. -/
def linearEquivOfContinuousMulEquiv (e : G ≃ₜ* H) :
    Additive (AbelianProPQuotient p G) ≃ₗ[ℤ_[p]] Additive (AbelianProPQuotient p H) where
  toLinearMap := mapLinear p G (ContinuousMonoidHom.toContinuousMonoidHom e)
  invFun := mapLinear p H (ContinuousMonoidHom.toContinuousMonoidHom e.symm)
  left_inv a := by
    obtain ⟨g, hg⟩ := surjective_mk p G a.toMul
    change map p (ContinuousMonoidHom.toContinuousMonoidHom e.symm)
      (map p (ContinuousMonoidHom.toContinuousMonoidHom e) a.toMul) = a.toMul
    rw [← hg, map_apply_mk, map_apply_mk]
    exact congrArg (mk p G) (e.symm_apply_apply g)
  right_inv a := by
    obtain ⟨h, hh⟩ := surjective_mk p H a.toMul
    change map p (ContinuousMonoidHom.toContinuousMonoidHom e)
      (map p (ContinuousMonoidHom.toContinuousMonoidHom e.symm) a.toMul) = a.toMul
    rw [← hh, map_apply_mk, map_apply_mk]
    exact congrArg (mk p H) (e.apply_symm_apply h)

/-- Transport to an actual pointed covering subgroup preserves its p-adic quotient rank. -/
theorem finrank_eq_of_continuousMulEquiv (e : G ≃ₜ* H) :
    Module.finrank ℤ_[p] (Additive (AbelianProPQuotient p G)) =
      Module.finrank ℤ_[p] (Additive (AbelianProPQuotient p H)) :=
  (linearEquivOfContinuousMulEquiv p e).finrank_eq

end ProCGroups.Abelian.AbelianProPQuotient
