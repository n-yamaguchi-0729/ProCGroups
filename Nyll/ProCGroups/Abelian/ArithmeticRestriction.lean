/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729).
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.Abelian.IntrinsicFirstQuotient
public import Mathlib.Topology.Algebra.IsUniformGroup.DiscreteSubgroup
public import Mathlib.Topology.Algebra.OpenSubgroup
public import Nyll.ProCGroups.Topologies.TopologicallyCharacteristicSubgroups

/-!
# Mixed kernels under restriction of the arithmetic group

Restricting the arithmetic group to a subgroup containing the entire geometric
subgroup preserves the literal embedded first and Sigma mixed kernels.
Thus restriction to an open constant Galois subgroup does not replace the
first geometric layer by a prime-restricted quotient. These equalities retain
the original inclusion maps and apply before choosing a finite constant field.
-/

@[expose] public section

noncomputable section

namespace ProCGroups.Abelian

universe u

variable {P : Type u} [Group P] [TopologicalSpace P] [IsTopologicalGroup P]

/-- Restriction of the arithmetic group retains the same embedded closed
geometric commutator, under the original inclusion of arithmetic groups. -/
theorem arithmeticFirstKernel_subgroupOf_map
    (D H : Subgroup P) (hDH : D ≤ H) :
    (arithmeticFirstKernel (D.subgroupOf H)).map H.subtype =
      arithmeticFirstKernel D := by
  let e : D.subgroupOf H ≃ₜ* D := Subgroup.subgroupOfContinuousMulEquivOfLe hDH
  ext x
  constructor
  · rintro ⟨h, ⟨d, hd, rfl⟩, rfl⟩
    refine ⟨e d, ?_, rfl⟩
    exact Subgroup.closedCommutator_map_le
      (ContinuousMonoidHom.toContinuousMonoidHom e) ⟨d, hd, rfl⟩
  · rintro ⟨d, hd, rfl⟩
    refine ⟨(e.symm d).val, ⟨e.symm d, ?_, rfl⟩, rfl⟩
    exact Subgroup.closedCommutator_map_le
      (ContinuousMonoidHom.toContinuousMonoidHom e.symm) ⟨d, hd, rfl⟩

namespace MixedAbelianProSigma

variable (sigma : Set ℕ)

/-- The actual Sigma mixed kernel is preserved by a topological group
isomorphism, without requiring a chosen presentation of either quotient. -/
theorem kernel_map_equiv
    {G H : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    [CompactSpace G] [CompactSpace H] (e : G ≃ₜ* H) :
    (kernel sigma G).map e.toMulEquiv.toMonoidHom = kernel sigma H := by
  apply le_antisymm
  · exact map_kernel_le sigma (ContinuousMonoidHom.toContinuousMonoidHom e)
  · intro h hh
    refine ⟨e.symm h, ?_, e.apply_symm_apply h⟩
    exact map_kernel_le sigma (ContinuousMonoidHom.toContinuousMonoidHom e.symm)
      ⟨h, hh, rfl⟩

/-- Restriction of the arithmetic group does not change the original embedded
Sigma mixed kernel when the entire geometric group is retained. -/
theorem arithmeticKernel_subgroupOf_map
    (D H : Subgroup P) [CompactSpace D] (hDH : D ≤ H) :
    (arithmeticKernel sigma (D.subgroupOf H)).map H.subtype =
      arithmeticKernel sigma D := by
  let e : D.subgroupOf H ≃ₜ* D := Subgroup.subgroupOfContinuousMulEquivOfLe hDH
  have : CompactSpace (D.subgroupOf H) := e.symm.toHomeomorph.compactSpace
  ext x
  constructor
  · rintro ⟨h, ⟨d, hd, rfl⟩, rfl⟩
    refine ⟨e d, ?_, rfl⟩
    exact map_kernel_le sigma (ContinuousMonoidHom.toContinuousMonoidHom e)
      ⟨d, hd, rfl⟩
  · rintro ⟨d, hd, rfl⟩
    refine ⟨(e.symm d).val, ⟨e.symm d, ?_, rfl⟩, rfl⟩
    exact map_kernel_le sigma (ContinuousMonoidHom.toContinuousMonoidHom e.symm)
      ⟨d, hd, rfl⟩

end MixedAbelianProSigma

end ProCGroups.Abelian

namespace AnabelianGeometry.FiniteField.ArithmeticSection

universe u v w

variable {P : Type u} {Γ : Type v} {Γ' : Type w}
  [Group P] [Group Γ] [Group Γ']
  [TopologicalSpace P] [TopologicalSpace Γ] [TopologicalSpace Γ']
  (π : P →ₜ* Γ) (G : OpenSubgroup Γ)

/-- The actual arithmetic inverse image of the open constant subgroup. -/
abbrev arithmeticPreimage : OpenSubgroup P := G.comap π.toMonoidHom π.continuous_toFun

/-- The original projection restricted to its actual arithmetic inverse image. -/
def restrictedArithmetic : arithmeticPreimage π G →ₜ* G where
  toFun x := ⟨π x.val, x.property⟩
  map_one' := Subtype.ext π.map_one
  map_mul' x y := Subtype.ext (π.map_mul x.val y.val)
  continuous_toFun := (π.continuous_toFun.comp continuous_subtype_val).subtype_mk _

/-- The same restricted projection with the specified actual constant labels. -/
def reparametrizedArithmetic (e : G ≃ₜ* Γ') : arithmeticPreimage π G →ₜ* Γ' :=
  (ContinuousMonoidHom.toContinuousMonoidHom e).comp (restrictedArithmetic π G)

end AnabelianGeometry.FiniteField.ArithmeticSection
