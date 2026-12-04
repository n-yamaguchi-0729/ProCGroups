/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729).
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.Abelian.SigmaMixedFunctoriality
public import Nyll.ProCGroups.Abelian.SigmaExactSequence

/-! # Continuous maps of geometric mixed quotients -/

@[expose] public section

noncomputable section

namespace ProCGroups.Abelian.MixedAbelianProSigma

universe u

variable {G H : Type u}
  [Group G] [Group H] [TopologicalSpace G] [TopologicalSpace H]
  [IsTopologicalGroup G] [IsTopologicalGroup H] [CompactSpace G] [CompactSpace H]

/-- The map of the original mixed quotients induced by a continuous group map. -/
def map (sigma : Set ℕ) (f : G →ₜ* H) :
    Quotient (G := G) sigma →ₜ* Quotient (G := H) sigma :=
  QuotientGroup.mapContinuousMonoidHom f
    (Subgroup.map_le_iff_le_comap.mp (map_kernel_le sigma f))

/-- The map of original mixed quotients sends a representative to its image. -/
@[simp] theorem map_apply_mk (sigma : Set ℕ) (f : G →ₜ* H) (g : G) :
    map sigma f (mk sigma g) = mk sigma (f g) := rfl

/-- A continuous group isomorphism gives the corresponding comparison
of the actual mixed quotients. -/
def congr (sigma : Set ℕ) (e : G ≃ₜ* H) :
    Quotient (G := G) sigma ≃ₜ* Quotient (G := H) sigma := by
  let f := map sigma (ContinuousMonoidHom.toContinuousMonoidHom e)
  let g := map sigma (ContinuousMonoidHom.toContinuousMonoidHom e.symm)
  apply ContinuousMulEquiv.ofHomInv f g
  · intro x
    obtain ⟨v, rfl⟩ := QuotientGroup.mk'_surjective (kernel sigma G) x
    change QuotientGroup.mk' (kernel sigma G) (e.symm (e v)) = _
    rw [e.symm_apply_apply]
  · intro y
    obtain ⟨v, rfl⟩ := QuotientGroup.mk'_surjective (kernel sigma H) y
    change QuotientGroup.mk' (kernel sigma H) (e (e.symm v)) = _
    rw [e.apply_symm_apply]

@[simp] theorem congr_apply_mk (sigma : Set ℕ) (e : G ≃ₜ* H) (g : G) :
    congr sigma e (mk sigma g) = mk sigma (e g) := rfl

end ProCGroups.Abelian.MixedAbelianProSigma
