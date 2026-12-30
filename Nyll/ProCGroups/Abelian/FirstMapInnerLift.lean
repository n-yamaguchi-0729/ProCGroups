/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.Abelian.ArithmeticMixedFirstMap
public import Mathlib.Algebra.Group.Subgroup.Map
public import Mathlib.GroupTheory.GroupAction.Basic

/-! # Lifting geometric conjugacy of projected decomposition groups -/

public section

noncomputable section

namespace ProCGroups.Abelian.MixedAbelianProSigma

universe u v w z l

section FirstProjection

variable {P Q : Type u} {Γ : Type v}
  [Group P] [TopologicalSpace P] [IsTopologicalGroup P]
  [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q]
  [Group Γ] [TopologicalSpace Γ]
  (π : P →ₜ* Γ) (ρ : Q →ₜ* Γ) (s : P →ₜ* Q) (hs : ∀ x, ρ (s x) = π x)

/-- Surjectivity survives passage to the first group. -/
theorem firstMapOverBase_surjective (hsur : Function.Surjective s) :
    Function.Surjective (firstMapOverBase π ρ s hs) := by
  intro y
  obtain ⟨q, rfl⟩ := QuotientGroup.mk'_surjective (arithmeticFirstKernel ρ.toMonoidHom.ker) y
  obtain ⟨x, rfl⟩ := hsur q
  exact ⟨arithmeticFirstMk π.toMonoidHom.ker x, rfl⟩

/-- The first projection retains the entire arithmetic label. -/
theorem firstMapOverBase_arithmetic (x : ArithmeticFirstQuotient π.toMonoidHom.ker) :
    arithmeticFirstProjection ρ (firstMapOverBase π ρ s hs x) = arithmeticFirstProjection π x := by
  obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective (arithmeticFirstKernel π.toMonoidHom.ker) x
  exact hs g

end FirstProjection

/-- If projected stabilizers detect geometric orbits, one inner comparison
after projection makes the two images of each original decomposition group
geometrically conjugate before projection. The resulting conjugator may
depend on the point. -/
theorem exists_geometric_conjugate_of_projected_inner
    {P : Type u} {Q : Type v} {T : Type w} {Γ : Type z} {X : Type l}
    [Group P] [Group Q] [Group T] [Group Γ] [MulAction Q X]
    (ρ : Q →* Γ) (σ : T →* Γ) (q : Q →* T)
    (hq : Function.Surjective q) (hmark : ∀ g, σ (q g) = ρ g)
    (e f : P →* Q) (δ : σ.ker) (hδ : ∀ g, q (f g) = δ.val⁻¹ * q (e g) * δ.val)
    (D : Subgroup P) (x y : X)
    (he : D.map e = MulAction.stabilizer Q x)
    (hf : D.map f = MulAction.stabilizer Q y)
    (hsep : ∀ b : ρ.ker, (MulAction.stabilizer Q (b.val • x)).map q =
        (MulAction.stabilizer Q y).map q →
      ∃ a : ρ.ker, a.val • (b.val • x) = y) :
    ∃ b : ρ.ker, (D.map e).map (MulAut.conj b.val).toMonoidHom = D.map f := by
  obtain ⟨g, hg⟩ := hq δ.val⁻¹
  have hρ : ρ g = 1 := by
    rw [← hmark, hg, map_inv, show σ δ.val = 1 from δ.property, inv_one]
  let b : ρ.ker := ⟨g, hρ⟩
  have hc : (q.comp (MulAut.conj b.val).toMonoidHom).comp e = q.comp f := by
    apply MonoidHom.ext
    intro t
    change q (g * e t * g⁻¹) = q (f t)
    rw [map_mul, map_mul, map_inv, hg, inv_inv, hδ]
  have hD : (MulAction.stabilizer Q (b.val • x)).map q =
      (MulAction.stabilizer Q y).map q := by
    rw [MulAction.stabilizer_smul_eq_stabilizer_map_conj, ← he, ← hf,
      Subgroup.map_map, Subgroup.map_map, Subgroup.map_map]
    exact congrArg (fun m : P →* T => D.map m) hc
  obtain ⟨a, ha⟩ := hsep b hD
  refine ⟨a * b, ?_⟩
  rw [he, hf, ← MulAction.stabilizer_smul_eq_stabilizer_map_conj,
    Subgroup.coe_mul, mul_smul, ha]

end ProCGroups.Abelian.MixedAbelianProSigma
