/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.Abelian.FirstQuotientAbelianization

/-!
# Relabeling a first quotient by a proved equality of geometric kernels

Changing the codomain of an arithmetic label does not change its first
quotient when the original kernels have been proved equal. The comparison
keeps every original representative. Conjugating a given first map by
these comparisons also keeps every original subgroup image and the same
full arithmetic abelianization map.
-/

@[expose] public section

noncomputable section

namespace ProCGroups.Abelian

universe u

section OneGroup

variable {P : Type u} [Group P] [TopologicalSpace P] [IsTopologicalGroup P]
  {D E : Subgroup P} [D.Normal] [E.Normal]

/-- The relabeling and its representative calculation, constructed together
from the proved equality of geometric kernels. -/
def arithmeticFirstKernelRelabelData (h : D = E) :
    {e : ArithmeticFirstQuotient D ≃ₜ* ArithmeticFirstQuotient E //
      ∀ g : P, e (arithmeticFirstMk D g) = arithmeticFirstMk E g} := by
  subst E
  exact ⟨ContinuousMulEquiv.refl _, fun _ => rfl⟩

/-- The quotient identity induced by an actual equality of the original
geometric subgroups. -/
def arithmeticFirstKernelRelabel (h : D = E) :
    ArithmeticFirstQuotient D ≃ₜ* ArithmeticFirstQuotient E :=
  (arithmeticFirstKernelRelabelData h).val

/-- Relabeling retains the literal original representative. -/
theorem arithmeticFirstKernelRelabel_apply_mk (h : D = E) (g : P) :
    arithmeticFirstKernelRelabel h (arithmeticFirstMk D g) = arithmeticFirstMk E g :=
  (arithmeticFirstKernelRelabelData h).property g

end OneGroup

variable {P Q : Type u}
  [Group P] [TopologicalSpace P] [IsTopologicalGroup P]
  [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q]
  {D D' : Subgroup P} [D.Normal] [D'.Normal]
  {E E' : Subgroup Q} [E.Normal] [E'.Normal]
  (hD : D = D') (hE : E = E')
  (e : ArithmeticFirstQuotient D ≃ₜ* ArithmeticFirstQuotient E)

/-- The specified first map with only its two equal-kernel labels changed. -/
def arithmeticFirstEquivRelabel :
    ArithmeticFirstQuotient D' ≃ₜ* ArithmeticFirstQuotient E' :=
  (arithmeticFirstKernelRelabel hD).symm.trans
    (e.trans (arithmeticFirstKernelRelabel hE))

/-- The relabeled first map commutes with the original quotient identities. -/
theorem arithmeticFirstEquivRelabel_apply (g : ArithmeticFirstQuotient D) :
    arithmeticFirstEquivRelabel hD hE e (arithmeticFirstKernelRelabel hD g) =
      arithmeticFirstKernelRelabel hE (e g) := by
  change arithmeticFirstKernelRelabel hE
      (e ((arithmeticFirstKernelRelabel hD).symm (arithmeticFirstKernelRelabel hD g))) = _
  rw [ContinuousMulEquiv.symm_apply_apply]

/-- A correspondence of original representatives is unchanged by relabeling. -/
theorem arithmeticFirstEquivRelabel_mk_of_eq
    (g : P) (h : Q) (he : e (arithmeticFirstMk D g) = arithmeticFirstMk E h) :
    arithmeticFirstEquivRelabel hD hE e (arithmeticFirstMk D' g) =
      arithmeticFirstMk E' h := by
  rw [← arithmeticFirstKernelRelabel_apply_mk hD g,
    arithmeticFirstEquivRelabel_apply, he, arithmeticFirstKernelRelabel_apply_mk]

/-- The exact original subgroup-image equality survives the change of label. -/
theorem arithmeticFirstEquivRelabel_subgroup_image
    (H : Subgroup P) (J : Subgroup Q)
    (hHJ : (H.map (arithmeticFirstMk D).toMonoidHom).map e.toMonoidHom =
      J.map (arithmeticFirstMk E).toMonoidHom) :
    (H.map (arithmeticFirstMk D').toMonoidHom).map
        (arithmeticFirstEquivRelabel hD hE e).toMonoidHom =
      J.map (arithmeticFirstMk E').toMonoidHom := by
  subst D'
  subst E'
  exact hHJ

/-- The full arithmetic abelianization map is the same specified map,
independently of the equal geometric-kernel labels. -/
theorem arithmeticAbelianEquivOfFirst_relabel
    [CompactSpace P] [T2Space P] [CompactSpace Q] [T2Space Q]
    [CompactSpace D] [CompactSpace D'] [CompactSpace E] [CompactSpace E'] :
    arithmeticAbelianEquivOfFirst D' E' (arithmeticFirstEquivRelabel hD hE e) =
      arithmeticAbelianEquivOfFirst D E e := by
  subst D'
  subst E'
  have he : arithmeticFirstEquivRelabel (rfl : D = D) (rfl : E = E) e = e := by
    ext g
    rfl
  rw [he]

end ProCGroups.Abelian
