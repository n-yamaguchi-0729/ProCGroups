/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.GaloisCohomology.Dimension.Embedding.HomogeneousCocycles

/-!
# Recovering continuous factor sets from homogeneous cycles

Evaluation on the triangle with vertices 1, g, gh reverses
homogenization, for arbitrary continuous coefficient actions.
-/

@[expose] public section

noncomputable section

open CategoryTheory TopRep ContRepresentation

namespace ContinuousCohomology

universe u

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {A : TopRep.{u} ℤ G}

namespace FactorSet

variable [LocallyCompactSpace G] (z : cocycles A 2)
  (hA : Continuous (fun t : G × A ↦ A.ρ t.1 t.2))

/-- A homogeneous continuous cocycle gives an inhomogeneous factor set. -/
def ofCocycle : FactorSet A where
  value g h := (((homogeneousCochains A).iCycles 2).hom z).val 1 g (g * h)
  continuous := by
    let q : C(G, C(G, C(G, A))) := (((homogeneousCochains A).iCycles 2).hom z).val
    change Continuous fun t : G × G ↦ q 1 t.1 (t.1 * t.2)
    exact continuous_eval.comp (((q 1).continuous.comp continuous_fst).prodMk
      (continuous_fst.mul continuous_snd))
  cocycle g h k := by
    have he := degreeTwo_equivariant A z g 1 h (h * k)
    rw [mul_one, ← mul_assoc] at he
    rw [he, ← mul_assoc]
    have hw := degreeTwo_cocycle_equation A z 1 g (g * h) (g * h * k)
    let q : C(G, C(G, C(G, A))) := (((homogeneousCochains A).iCycles 2).hom z).val
    change q g (g * h) (g * h * k) - q 1 (g * h) (g * h * k) +
      q 1 g (g * h * k) - q 1 g (g * h) = 0 at hw
    change q 1 g (g * h) + q 1 (g * h) (g * h * k) =
      q g (g * h) (g * h * k) + q 1 g (g * h * k)
    apply Eq.symm
    apply sub_eq_zero.mp
    abel_nf at hw ⊢
    exact hw

/-- Homogenizing the factor set recovers the original cycle. -/
theorem homogeneous_ofCocycle :
    (ofCocycle z).homogeneous hA = (homogeneousCochains A).iCycles 2 z := by
  apply Subtype.ext
  ext x y w
  rw [homogeneous_apply]
  dsimp only [ofCocycle]
  rw [mul_assoc, mul_inv_cancel_left, degreeTwo_equivariant, mul_one, mul_inv_cancel_left,
    mul_inv_cancel_left]

/-- Every actual homogeneous continuous cocycle is represented exactly
by a factor set. -/
theorem toCocycle_ofCocycle : (ofCocycle z).toCocycle hA = z := by
  let F := forget₂ (TopModuleCat ℤ) (ModuleCat ℤ)
  apply (ModuleCat.mono_iff_injective (F.map ((homogeneousCochains A).iCycles 2))).mp inferInstance
  exact ((ofCocycle z).iCycles_toCocycle hA).trans (homogeneous_ofCocycle z hA)

end FactorSet
end ContinuousCohomology
