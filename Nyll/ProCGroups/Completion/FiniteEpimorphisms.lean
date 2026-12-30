/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.FiniteGeneration.CharacteristicChainsAndIndices

/-!
# Finite quotients of small groups

Finitely many open normal subgroups of each fixed index suffice for
finiteness of the epimorphism set to a finite group. After fixing the
kernel the possible maps are determined on a single finite quotient.
-/

@[expose] public section

namespace ProCGroups.Completion

open FiniteGeneration

variable {G Q : Type*} [Group G] [TopologicalSpace G]
  [Group Q] [TopologicalSpace Q] [Finite Q] [DiscreteTopology Q]

/-- A small topological group has only finitely many continuous
epimorphisms to each finite discrete target. -/
theorem finite_epimorphisms (h : HasFiniteOpenNormalSubgroupsOfIndex G) :
    Finite {f : G →ₜ* Q // Function.Surjective f} := by
  let S := {f : G →ₜ* Q | Function.Surjective f}
  let k (f : G →ₜ* Q) := f.toMonoidHom.ker
  change Finite S
  apply Set.finite_coe_iff.mpr
  apply Set.Finite.of_finite_fibers k
  · apply (h (Nat.card Q)).subset
    rintro _ ⟨f, hf, rfl⟩
    let e := QuotientGroup.quotientKerEquivOfSurjective f.toMonoidHom hf
    exact ⟨inferInstance, (isOpen_discrete {1}).preimage f.continuous,
      Finite.of_injective e e.injective, Nat.card_congr e.toEquiv⟩
  · rintro _ ⟨f, hf, rfl⟩
    let K := k f
    let e := QuotientGroup.quotientKerEquivOfSurjective f.toMonoidHom hf
    have : Finite (G ⧸ K) := Finite.of_injective e e.injective
    let R := S ∩ k ⁻¹' {K}
    let lift (g : R) : (G ⧸ K) → Q :=
      QuotientGroup.lift K g.val.toMonoidHom (show k g.val = K from g.property.2).ge
    apply Set.finite_coe_iff.mp
    refine Finite.of_injective lift fun g g' he ↦ ?_
    apply Subtype.ext
    exact ContinuousMonoidHom.ext fun x ↦ congrFun he (QuotientGroup.mk x)

end ProCGroups.Completion
