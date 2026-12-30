/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.ProC.MaximalQuotients.UniversalProperty
public import Nyll.ProCGroups.Topologies.Conjugation

/-!
# Residual cores under arithmetic conjugation

A topological group isomorphism transports closed normal subgroups and
the associated quotient bases. Consequently the pro-`C` residual core
is invariant under topological automorphisms for any finite group class
`C`. In particular, the residual core of a normal geometric subgroup
is normal in the arithmetic group.
-/

@[expose] public section

noncomputable section

namespace ProCGroups.ProC

universe u

variable (C : FiniteGroupClass.{u})
  {P Q : Type u} [Group P] [TopologicalSpace P] [IsTopologicalGroup P]
  [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q]

private theorem map_proCResidualCore_le_of_equiv (e : P ≃ₜ* Q) :
    (proCResidualCore C P).map e.toMulEquiv.toMonoidHom ≤ proCResidualCore C Q := by
  apply le_sInf
  rintro _ ⟨N, rfl⟩
  apply Subgroup.map_le_iff_le_comap.mpr
  let M := N.toSubgroup.comap e.toMulEquiv.toMonoidHom
  have hM : IsClosed (M : Set P) := N.isClosed'.preimage e.continuous
  let q : P ⧸ M ≃ₜ* Q ⧸ N.toSubgroup :=
    QuotientGroup.congrₜ M N.toSubgroup e
      (Subgroup.map_comap_eq_self_of_surjective e.surjective _)
  exact proCResidualCore_le_of_proCQuotient M hM
    (HasOpenNormalBasisInClass.ofContinuousMulEquiv N.quotient_hasOpenNormalBasisInClass q.symm)

/-- A topological group isomorphism transports the residual core for
any class of finite groups, without a subgroup closure assumption. -/
theorem map_proCResidualCore_eq_of_equiv (e : P ≃ₜ* Q) :
    (proCResidualCore C P).map e.toMulEquiv.toMonoidHom = proCResidualCore C Q := by
  apply le_antisymm (map_proCResidualCore_le_of_equiv C e)
  intro y hy
  exact ⟨e.symm y, map_proCResidualCore_le_of_equiv C e.symm ⟨y, hy, rfl⟩,
    e.apply_symm_apply y⟩

variable (D : Subgroup P)

/-- The geometric pro-`C` residual core as a subgroup of the arithmetic group. -/
def arithmeticProCKernel : Subgroup P := (proCResidualCore C D).map D.subtype

/-- The geometric reduction only kills elements in the geometric subgroup. -/
theorem arithmeticProCKernel_le : arithmeticProCKernel C D ≤ D := by
  rintro _ ⟨d, _, rfl⟩
  exact d.property

/-- Arithmetic conjugation preserves the residual core. -/
instance arithmeticProCKernel_normal [D.Normal] : (arithmeticProCKernel C D).Normal := by
  constructor
  rintro _ ⟨d, hd, rfl⟩ g
  let e := Subgroup.conjNormalContinuousMulEquiv D g
  have he : e d ∈ proCResidualCore C D :=
    (map_proCResidualCore_eq_of_equiv C e).le ⟨d, hd, rfl⟩
  exact ⟨e d, he, rfl⟩

/-- The embedded residual core of a closed geometric subgroup is closed. -/
theorem arithmeticProCKernel_isClosed (hD : IsClosed (D : Set P)) :
    IsClosed (arithmeticProCKernel C D : Set P) :=
  hD.isClosedEmbedding_subtypeVal.isClosedMap _ (proCResidualCore_isClosed C D)

end ProCGroups.ProC
