/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.ProC.MaximalQuotients.NilpotentCharacters.Generation
public import Nyll.ProCGroups.FiniteGroups.NilpotentVariety
public import Nyll.ProCGroups.ProC.MaximalQuotients.ArithmeticProCMaximality

/-!
# Finite generation after geometric pronilpotent reduction

The geometric group maps continuously onto the kernel of the arithmetic
projection after reduction. Pullback of prime characters along this map
is injective. Consequently character counts on the original geometric
group give a bound on the number of generators of the reduced kernel.
-/

@[expose] public section

namespace ProCGroups.ProC

open FiniteGroupClass FiniteGeneration

variable {D P Q : Type*} [Group D] [TopologicalSpace D] [Group P] [TopologicalSpace P]
  [IsTopologicalGroup P] [CompactSpace P] [T2Space P] [TotallyDisconnectedSpace P]
  [Group Q] [TopologicalSpace Q] [T1Space Q]

/-- A uniform prime character bound on the geometric source bounds
the number of generators of the kernel after geometric pronilpotent
reduction. Exactness is required only at the middle group. -/
theorem topologicallyGeneratedByAtMost_arithmeticProCProjection_ker_of_nilpotent_characters
    (i : D →ₜ* P) (π : P →ₜ* Q) (he : π.toMonoidHom.ker = i.toMonoidHom.range)
    (d : ℕ) (hc : ∀ p : ℕ, p.Prime → Finite (D →ₜ* Multiplicative (ZMod p)) ∧
      Nat.card (D →ₜ* Multiplicative (ZMod p)) ≤ p ^ d) :
    TopologicallyGeneratedByAtMost d (arithmeticProCProjection nilpotent π).toMonoidHom.ker := by
  let j : D →ₜ* π.toMonoidHom.ker :=
    ⟨i.toMonoidHom.codRestrict _ (fun x ↦ he.ge ⟨x, rfl⟩), i.continuous.subtype_mk _⟩
  have hj : Function.Surjective j := by
    intro x
    obtain ⟨y, hy⟩ := he.le x.property
    exact ⟨y, Subtype.ext hy⟩
  let r := arithmeticProCGeometricProjection nilpotent π
  have hr : Function.Surjective r :=
    (arithmeticProCGeometricEquiv nilpotent π).surjective.comp (QuotientGroup.mk'_surjective _)
  apply (topologicallyGeneratedByAtMost_iff_pronilpotent_characters
    (arithmeticProCProjection_ker_hasOpenNormalBasisInClass nilpotent_formation π) d).mpr
  exact fun p hp ↦ character_bound_of_surjective (r.comp j) (hr.comp hj) (hc p hp)

/-- A uniform bound on the original geometric character counts implies
topological finite generation of the geometrically pronilpotent kernel. -/
theorem topologicallyFinitelyGenerated_arithmeticProCProjection_ker_of_nilpotent_characters
    (i : D →ₜ* P) (π : P →ₜ* Q) (he : π.toMonoidHom.ker = i.toMonoidHom.range)
    (d : ℕ) (hc : ∀ p : ℕ, p.Prime → Finite (D →ₜ* Multiplicative (ZMod p)) ∧
      Nat.card (D →ₜ* Multiplicative (ZMod p)) ≤ p ^ d) :
    TopologicallyFinitelyGenerated (arithmeticProCProjection nilpotent π).toMonoidHom.ker :=
  topologicallyFinitelyGenerated_iff_exists_topologicallyGeneratedByAtMost.mpr
    ⟨d, topologicallyGeneratedByAtMost_arithmeticProCProjection_ker_of_nilpotent_characters
      i π he d hc⟩

end ProCGroups.ProC
