/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.Abelian.FirstQuotientAbelianization
public import Mathlib.Algebra.Group.End

/-!
# Original abelian subgroup images from conjugacy in the first quotient

Recovered decomposition and inertia groups are naturally specified up to
conjugacy. Conjugation in the original first quotient can be lifted through
the actual first projection. Its original abelian image is unchanged.
Thus the original arithmetic abelianization comparison transports actual
subgroup images even when only their first-quotient conjugacy is supplied.
-/

@[expose] public section

noncomputable section

namespace ProCGroups.Abelian

universe u

/-- Conjugating an original subgroup does not change its image in the
original topological abelianization. -/
theorem subgroup_abelian_image_conjugate
    {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (H : Subgroup G) (g : G) :
    (H.map (MulAut.conj g).toMonoidHom).map (TopologicalAbelianization.mk G) =
      H.map (TopologicalAbelianization.mk G) := by
  rw [Subgroup.map_map]
  apply congrArg (fun f : G →* TopologicalAbelianization G => H.map f)
  apply MonoidHom.ext
  intro x
  change TopologicalAbelianization.mk G (g * x * g⁻¹) = TopologicalAbelianization.mk G x
  rw [map_mul, map_mul, map_inv,
    mul_comm (TopologicalAbelianization.mk G g) (TopologicalAbelianization.mk G x),
    mul_assoc, mul_inv_cancel, mul_one]

variable {P Q : Type u}
    [Group P] [TopologicalSpace P] [IsTopologicalGroup P] [CompactSpace P] [T2Space P]
    [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] [CompactSpace Q] [T2Space Q]
    (D : Subgroup P) (E : Subgroup Q)
    [D.Normal] [E.Normal] [CompactSpace D] [CompactSpace E]
    (e : ArithmeticFirstQuotient D ≃ₜ* ArithmeticFirstQuotient E)

omit [CompactSpace P] [T2Space P] [CompactSpace Q] [T2Space Q]
  [CompactSpace D] [CompactSpace E] in
/-- Conjugacy of the actual subgroup images in the first quotient is
sufficient for equality of their original arithmetic abelian images.
No compatible choice of normalization primes is required. -/
theorem arithmeticAbelianEquivOfFirst_subgroup_image_of_conjugate
    (H : Subgroup P) (J : Subgroup Q)
    (hHJ : ∃ b : ArithmeticFirstQuotient E,
      (H.map (arithmeticFirstMk D).toMonoidHom).map e.toMulEquiv.toMonoidHom =
        (J.map (arithmeticFirstMk E).toMonoidHom).map (MulAut.conj b).toMonoidHom) :
    (H.map (TopologicalAbelianization.mk P)).map
        (arithmeticAbelianEquivOfFirst D E e).toMulEquiv.toMonoidHom =
      J.map (TopologicalAbelianization.mk Q) := by
  obtain ⟨b, hb⟩ := hHJ
  obtain ⟨h, hh⟩ := QuotientGroup.mk'_surjective (arithmeticFirstKernel E) b
  change arithmeticFirstMk E h = b at hh
  let J' := J.map (MulAut.conj h).toMonoidHom
  have hconj : (arithmeticFirstMk E).toMonoidHom.comp (MulAut.conj h).toMonoidHom =
      (MulAut.conj b).toMonoidHom.comp (arithmeticFirstMk E).toMonoidHom := by
    apply MonoidHom.ext
    intro q
    change arithmeticFirstMk E (h * q * h⁻¹) = b * arithmeticFirstMk E q * b⁻¹
    rw [map_mul, map_mul, map_inv, hh]
  have hJ' : J'.map (arithmeticFirstMk E).toMonoidHom =
      (J.map (arithmeticFirstMk E).toMonoidHom).map (MulAut.conj b).toMonoidHom := by
    change (J.map (MulAut.conj h).toMonoidHom).map (arithmeticFirstMk E).toMonoidHom = _
    rw [Subgroup.map_map, Subgroup.map_map, hconj]
  exact (arithmeticAbelianEquivOfFirst_subgroup_image D E e H J'
    (hb.trans hJ'.symm)).trans (subgroup_abelian_image_conjugate J h)

end ProCGroups.Abelian
