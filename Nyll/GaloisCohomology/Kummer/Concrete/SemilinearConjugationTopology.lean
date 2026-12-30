/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.FieldTheory.KrullTopology
public import Mathlib.LinearAlgebra.Dimension.Free
public import Mathlib.Topology.Algebra.Group.Basic
public import Mathlib.Topology.Algebra.ContinuousMonoidHom
public import Nyll.GaloisCohomology.Kummer.Concrete.SemilinearConjugation
import StacksCore.FieldTheory.KrullTopology

/-!
# Continuity of semilinear Galois conjugation

Conjugation sends the condition of taking `x` to `y` to the corresponding
condition on the inverse images under the field automorphism. These conditions
are open and test continuity for the Krull topology by Stacks Tag 0BMJ.
-/

@[expose] public section

namespace KummerTheory

open scoped Topology

variable {K Ω : Type*} [Field K] [Field Ω] [Algebra K Ω]
  [Algebra.IsAlgebraic K Ω]

/-- Semilinear conjugation is continuous for the Krull topology. -/
theorem semilinearGaloisConjugateEquiv_continuous (τ : K ≃+* K) (e : Ω ≃+* Ω)
    (he : ∀ k : K, e (algebraMap K Ω k) = algebraMap K Ω (τ k)) :
    Continuous (semilinearGaloisConjugateEquiv τ e he) := by
  apply _root_.continuous_krullTopology
  intro x y
  convert _root_.isOpen_krullTopology_apply_eq' K (e.symm x) (e.symm y) using 1
  ext σ
  simp only [Set.mem_ofPred_eq, semilinearGaloisConjugateEquiv_apply,
    semilinearGaloisConjugate_apply, RingEquiv.eq_symm_apply]

/-- Semilinear conjugation is a continuous automorphism of the relative
Galois group, including continuity of its inverse. -/
def semilinearGaloisConjugateContinuousEquiv (τ : K ≃+* K) (e : Ω ≃+* Ω)
    (he : ∀ k : K, e (algebraMap K Ω k) = algebraMap K Ω (τ k)) :
    Gal(Ω/K) ≃ₜ* Gal(Ω/K) where
  toMulEquiv := semilinearGaloisConjugateEquiv τ e he
  continuous_toFun := semilinearGaloisConjugateEquiv_continuous τ e he
  continuous_invFun := semilinearGaloisConjugateEquiv_continuous τ.symm e.symm
    (semilinear_symm_algebraMap τ e he)

/-- The continuous conjugation evaluates by the constructed algebraic
conjugation. -/
theorem semilinearGaloisConjugateContinuousEquiv_apply (τ : K ≃+* K) (e : Ω ≃+* Ω)
    (he : ∀ k : K, e (algebraMap K Ω k) = algebraMap K Ω (τ k))
    (σ : Gal(Ω/K)) :
    semilinearGaloisConjugateContinuousEquiv τ e he σ =
      semilinearGaloisConjugate τ e he σ := by
  rfl

end KummerTheory
