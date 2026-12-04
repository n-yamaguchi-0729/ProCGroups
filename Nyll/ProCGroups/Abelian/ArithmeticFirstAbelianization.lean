/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.Abelian.ArithmeticFirstQuotient
public import Nyll.ProCGroups.Abelian.TopologicalAbelianization
public import Nyll.ProCGroups.Topologies.ContinuousMonoidHom
public import Nyll.ProCGroups.Topologies.ContinuousMulEquiv

/-!
# The original full abelianization of the arithmetic first quotient

The closed commutator of a normal subgroup maps into the original ambient
closed commutator. Thus the existing arithmetic first quotient carries
its canonical projection to the original full arithmetic abelianization.
The projection is defined once, with its original representative formula.
-/

@[expose] public section

noncomputable section

namespace ProCGroups.Abelian

universe u

variable {P : Type u} [Group P] [TopologicalSpace P] [IsTopologicalGroup P]

/-- The existing first arithmetic kernel lies in the original full
closed commutator, by naturality under the actual subgroup inclusion. -/
theorem arithmeticFirstKernel_le_closedCommutator (D : Subgroup P) :
    arithmeticFirstKernel D ≤ Subgroup.closedCommutator P :=
  Subgroup.closedCommutator_map_le (ContinuousMonoidHom.subtype D)

variable (D : Subgroup P) [D.Normal]

/-- The canonical map from the existing first geometric abelian quotient
to the full abelianization of the original arithmetic group. -/
def arithmeticFirstToAbelianization :
    ArithmeticFirstQuotient D →ₜ* TopologicalAbelianization P :=
  QuotientGroup.liftₜ (arithmeticFirstKernel D) (TopologicalAbelianization.mkₜ P) (by
    intro p hp
    exact TopologicalAbelianization.mk_eq_one_iff.mpr
      (arithmeticFirstKernel_le_closedCommutator D hp))

/-- The canonical first-quotient map retains the original arithmetic
abelian class on the same representative. -/
@[simp] theorem arithmeticFirstToAbelianization_apply_mk (p : P) :
    arithmeticFirstToAbelianization D (arithmeticFirstMk D p) =
      TopologicalAbelianization.mk P p := rfl

/-- The first geometric quotient and its full-abelian projection compose
to the original arithmetic abelianization map. -/
theorem arithmeticFirstToAbelianization_comp_mk :
    (arithmeticFirstToAbelianization D).comp (arithmeticFirstMk D) =
      TopologicalAbelianization.mkₜ P := by
  apply ContinuousMonoidHom.toMonoidHom_injective
  apply MonoidHom.ext
  intro p
  rfl

/-- Conjugate first-quotient images have the same original full arithmetic
abelian class, with no lift of the quotient conjugator required. -/
theorem abelianization_eq_of_arithmeticFirst_conjugate
    (a b : P) (δ : ArithmeticFirstQuotient D)
    (h : arithmeticFirstMk D a = δ * arithmeticFirstMk D b * δ⁻¹) :
    TopologicalAbelianization.mk P a = TopologicalAbelianization.mk P b := by
  have hab := congrArg (arithmeticFirstToAbelianization D) h
  simpa only [map_mul, map_inv, arithmeticFirstToAbelianization_apply_mk,
    mul_inv_cancel_comm] using hab

/-- Abelianizing the existing first geometric quotient gives the original
full arithmetic abelianization. The forward map is the lift of the existing
projection, and the inverse is induced by the original first quotient map. -/
noncomputable def arithmeticFirstAbelianizationEquiv :
    TopologicalAbelianization (ArithmeticFirstQuotient D) ≃ₜ*
      TopologicalAbelianization P := by
  let f := TopologicalAbelianization.lift (arithmeticFirstToAbelianization D)
  let g := TopologicalAbelianization.map (arithmeticFirstMk D)
  exact ProCGroups.ContinuousMulEquiv.ofHomInv f g
    (by
      intro a
      obtain ⟨q, rfl⟩ :=
        TopologicalAbelianization.surjective_mk (ArithmeticFirstQuotient D) a
      obtain ⟨p, rfl⟩ := QuotientGroup.mk'_surjective (arithmeticFirstKernel D) q
      rfl)
    (by
      intro a
      obtain ⟨p, rfl⟩ := TopologicalAbelianization.surjective_mk P a
      rfl)

/-- The equivalence retains the existing full-abelian projection on every
original first-quotient representative. -/
@[simp] theorem arithmeticFirstAbelianizationEquiv_apply_mk
    (q : ArithmeticFirstQuotient D) :
    arithmeticFirstAbelianizationEquiv D
        (TopologicalAbelianization.mk (ArithmeticFirstQuotient D) q) =
      arithmeticFirstToAbelianization D q := rfl

/-- The inverse equivalence is the abelianization of the same original
first quotient map, evaluated on the same original arithmetic representative. -/
@[simp] theorem arithmeticFirstAbelianizationEquiv_symm_apply_mk (p : P) :
    (arithmeticFirstAbelianizationEquiv D).symm (TopologicalAbelianization.mk P p) =
      TopologicalAbelianization.mk (ArithmeticFirstQuotient D) (arithmeticFirstMk D p) := rfl

/-- The inverse also preserves the existing projection on an arbitrary
first-quotient element, without choosing or assuming a compatible lift. -/
theorem arithmeticFirstAbelianizationEquiv_symm_toAbelianization
    (q : ArithmeticFirstQuotient D) :
    (arithmeticFirstAbelianizationEquiv D).symm (arithmeticFirstToAbelianization D q) =
      TopologicalAbelianization.mk (ArithmeticFirstQuotient D) q := by
  rw [← arithmeticFirstAbelianizationEquiv_apply_mk D q]
  exact (arithmeticFirstAbelianizationEquiv D).symm_apply_apply _

end ProCGroups.Abelian
