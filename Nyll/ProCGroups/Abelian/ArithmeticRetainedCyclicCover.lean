/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/
module

public import Nyll.ProCGroups.Abelian.ArithmeticRetainedAbelianCover
public import Nyll.ProCGroups.Abelian.TopologicalAbelianization

/-!
# Actual cyclic character covers and their retained arithmetic quotients

The covering subgroup is the kernel of the supplied original character. Its geometric
abelianness is proved from commutativity of the character target. Compatibility of two
characters up to a coefficient automorphism gives the cover equivalence, retaining the
original marked arithmetic projection.
-/

@[expose] public section
noncomputable section

namespace ProCGroups.Abelian

open MixedAbelianProSigma

universe u v w

/-- The actual open covering subgroup defined by a continuous discrete character. -/
def cyclicCharacterKernel
    {G C : Type*} [Group G] [TopologicalSpace G]
    [Group C] [TopologicalSpace C] [DiscreteTopology C] (χ : G →ₜ* C) :
    OpenSubgroup G where
  toSubgroup := χ.toMonoidHom.ker
  isOpen' := (isOpen_discrete ({1} : Set C)).preimage χ.continuous

local instance compactCyclicCharacterKernel
    {G C : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
    [Group C] [TopologicalSpace C] [DiscreteTopology C] (χ : G →ₜ* C) :
    CompactSpace (cyclicCharacterKernel χ : Subgroup G) :=
  (cyclicCharacterKernel χ).isClosed.isClosedEmbedding_subtypeVal.compactSpace

local instance compactCyclicArithmeticKernel
    {G Γ : Type*} [Group G] [TopologicalSpace G] [CompactSpace G]
    [Group Γ] [TopologicalSpace Γ] [T2Space Γ] (π : G →ₜ* Γ) :
    CompactSpace π.toMonoidHom.ker :=
  (ContinuousMonoidHom.isClosed_ker π).isClosedEmbedding_subtypeVal.compactSpace

section CyclicRetention

variable {P : Type u} {Γ : Type v} {C : Type w}
    [Group P] [TopologicalSpace P] [IsTopologicalGroup P] [CompactSpace P] [T2Space P]
    [Group Γ] [TopologicalSpace Γ] [T2Space Γ]
    [CommGroup C] [TopologicalSpace C] [DiscreteTopology C]
    (π : P →ₜ* Γ) (χ : ArithmeticMetabelianQuotient π.toMonoidHom.ker →ₜ* C)

omit [CompactSpace P] [T2Space P] [T2Space Γ] in
/-- The geometric commutator belongs to the original cover defined by an
actual character, without an abelian-cover hypothesis. -/
theorem cyclicCharacter_firstKernel_le :
    arithmeticFirstKernel π.toMonoidHom.ker ≤
      (arithmeticMetabelianCoverPreimage π (cyclicCharacterKernel χ) : Subgroup P) := by
  let D := π.toMonoidHom.ker
  let f : D →ₜ* C := χ.comp ((arithmeticMetabelianMk D).comp
    ⟨D.subtype, continuous_subtypeVal⟩)
  rintro x ⟨d, hd, rfl⟩
  change f d = 1
  calc
    f d = TopologicalAbelianization.lift f (TopologicalAbelianization.mk D d) := rfl
    _ = TopologicalAbelianization.lift f 1 := congrArg (TopologicalAbelianization.lift f)
      (TopologicalAbelianization.mk_eq_one_iff.mpr hd)
    _ = 1 := (TopologicalAbelianization.lift f).map_one

/-- The arithmetic first geometric quotient of an actual character cover is
retained by the base's geometric metabelian quotient. -/
def retainedCyclicArithmeticAbelianCoverEquiv :
    ArithmeticFirstQuotient
        (arithmeticMetabelianCoverBase π (cyclicCharacterKernel χ)).toMonoidHom.ker ≃ₜ*
      ArithmeticFirstQuotient
        (retainedArithmeticCoverBase π (cyclicCharacterKernel χ)).toMonoidHom.ker :=
  retainedArithmeticAbelianCoverEquiv π (cyclicCharacterKernel χ)
    (cyclicCharacter_firstKernel_le π χ)

end CyclicRetention

section CharacterTransport

variable {G H C E : Type*}
    [Group G] [TopologicalSpace G] [Group H] [TopologicalSpace H]
    [Group C] [TopologicalSpace C] [DiscreteTopology C]
    [Group E] [TopologicalSpace E] [DiscreteTopology E]
    (χ : G →ₜ* C) (ψ : H →ₜ* E) (e : G ≃ₜ* H) (a : C ≃* E)
    (hχ : ∀ x, ψ (e x) = a (χ x))

/-- Compatible original characters determine the actual cover equivalence. -/
def cyclicCharacterKernelEquiv :
    (cyclicCharacterKernel χ : Subgroup G) ≃ₜ* (cyclicCharacterKernel ψ : Subgroup H) := by
  have hforward (x : (cyclicCharacterKernel χ : Subgroup G)) : ψ (e x.val) = 1 :=
    (hχ x.val).trans ((congrArg a x.property).trans a.map_one)
  have hback (y : (cyclicCharacterKernel ψ : Subgroup H)) : χ (e.symm y.val) = 1 := by
    apply a.injective
    calc
      a (χ (e.symm y.val)) = ψ (e (e.symm y.val)) := (hχ _).symm
      _ = ψ y.val := congrArg ψ (e.apply_symm_apply y.val)
      _ = 1 := y.property
      _ = a 1 := a.map_one.symm
  let f : (cyclicCharacterKernel χ : Subgroup G) →ₜ* (cyclicCharacterKernel ψ : Subgroup H) :=
    { toFun x := ⟨e x.val, hforward x⟩
      map_one' := Subtype.ext e.map_one
      map_mul' x y := Subtype.ext (e.map_mul x.val y.val)
      continuous_toFun := (e.continuous.comp continuous_subtypeVal).subtype_mk hforward }
  let g : (cyclicCharacterKernel ψ : Subgroup H) →ₜ* (cyclicCharacterKernel χ : Subgroup G) :=
    { toFun y := ⟨e.symm y.val, hback y⟩
      map_one' := Subtype.ext e.symm.map_one
      map_mul' x y := Subtype.ext (e.symm.map_mul x.val y.val)
      continuous_toFun := (e.symm.continuous.comp continuous_subtypeVal).subtype_mk hback }
  exact ContinuousMulEquiv.ofHomInv f g
    (fun x => Subtype.ext (e.symm_apply_apply x.val))
    (fun y => Subtype.ext (e.apply_symm_apply y.val))

/-- The covering equivalence is the given original arithmetic map on representatives. -/
theorem cyclicCharacterKernelEquiv_val (x : (cyclicCharacterKernel χ : Subgroup G)) :
    (cyclicCharacterKernelEquiv χ ψ e a hχ x).val = e x.val := rfl

end CharacterTransport

section MarkedTransport

variable {G H C E Γ : Type*}
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
    [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [CompactSpace H] [T2Space H]
    [Group C] [TopologicalSpace C] [DiscreteTopology C]
    [Group E] [TopologicalSpace E] [DiscreteTopology E]
    [Group Γ] [TopologicalSpace Γ] [T2Space Γ]
    (πG : G →ₜ* Γ) (πH : H →ₜ* Γ)
    (χ : G →ₜ* C) (ψ : H →ₜ* E) (e : G ≃ₜ* H) (a : C ≃* E)
    (hχ : ∀ x, ψ (e x) = a (χ x)) (hbase : ∀ x, πH (e x) = πG x)

/-- The original base projection restricted to a character cover. -/
def cyclicCharacterCoverBase : (cyclicCharacterKernel χ : Subgroup G) →ₜ* Γ :=
  πG.comp ⟨(cyclicCharacterKernel χ : Subgroup G).subtype, continuous_subtypeVal⟩

/-- The given marked arithmetic isomorphism induces the first geometric
arithmetic isomorphism of its corresponding actual cyclic covers. -/
def cyclicCharacterCoverFirstEquiv :
    ArithmeticFirstQuotient (cyclicCharacterCoverBase πG χ).toMonoidHom.ker ≃ₜ*
      ArithmeticFirstQuotient (cyclicCharacterCoverBase πH ψ).toMonoidHom.ker := by
  let f := cyclicCharacterKernelEquiv χ ψ e a hχ
  exact arithmeticFirstCongr (cyclicCharacterCoverBase πG χ).toMonoidHom.ker
    (cyclicCharacterCoverBase πH ψ).toMonoidHom.ker f
      (retainedArithmetic_map_kernel (cyclicCharacterCoverBase πG χ)
        (cyclicCharacterCoverBase πH ψ) (ContinuousMonoidHom.ofClass f)
          f.surjective (fun x => hbase x.val))

omit [CompactSpace H] in
/-- The induced cover comparison agrees with the specified arithmetic
isomorphism on each original representative. -/
theorem cyclicCharacterCoverFirstEquiv_apply_mk
    (x : (cyclicCharacterKernel χ : Subgroup G)) :
    cyclicCharacterCoverFirstEquiv πG πH χ ψ e a hχ hbase
        (arithmeticFirstMk (cyclicCharacterCoverBase πG χ).toMonoidHom.ker x) =
      arithmeticFirstMk (cyclicCharacterCoverBase πH ψ).toMonoidHom.ker
        (cyclicCharacterKernelEquiv χ ψ e a hχ x) := rfl

end MarkedTransport
end ProCGroups.Abelian
