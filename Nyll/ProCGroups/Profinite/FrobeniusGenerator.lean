/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.Order.CountableCosets
public import Nyll.ProCGroups.Generation.Procyclic
public import Nyll.SchemeTheory.RingTheory.FieldExtensions.FiniteFrobeniusFixed
public import Mathlib.FieldTheory.Galois.Infinite
public import Mathlib.FieldTheory.Galois.Profinite

/-!
# A dense Frobenius subgroup

The argument works over an arbitrary finite field and in every algebraic
extension. In the infinite case this gives a proper dense subgroup with
the same fixed field as the full Galois group.
-/

@[expose] public section

namespace ProCGroups

open IntermediateField FiniteField

variable (k Ω : Type*) [Field k] [Field Ω] [Algebra k Ω]
  [Algebra.IsAlgebraic k Ω]

/-- Every algebraic extension of a finite field is Galois. Each element
already lies in a finite subextension, where its minimal polynomial splits. -/
theorem isGalois_of_finite_base [Finite k] : IsGalois k Ω := by
  refine isGalois_iff.mpr ⟨inferInstance, ⟨fun x ↦ ?_⟩⟩
  let E := IntermediateField.adjoin k ({x} : Set Ω)
  have : Finite E := Module.finite_of_finite k
  let y : E := ⟨x, subset_adjoin k _ rfl⟩
  have he := (Normal.splits (inferInstance : Normal k E) y).map (algebraMap E Ω)
  rw [Polynomial.map_map, ← IsScalarTower.algebraMap_eq,
    ← minpoly.algHom_eq E.val E.val.injective] at he
  exact he

variable [Fintype k]

/-- The subgroup of integral powers of Frobenius fixes precisely the base field. -/
theorem fixedField_zpowers_frobenius :
    fixedField (Subgroup.zpowers (frobeniusAlgEquivOfAlgebraic k Ω)) = ⊥ := by
  refine bot_unique fun x hx ↦ IntermediateField.mem_bot.mpr ?_
  exact (LocalClassFieldTheory.mem_range_algebraMap_iff_frobenius_fixed_in k Ω x).mpr
    ((mem_fixedField_iff _ _).mp hx _ (Subgroup.mem_zpowers _))

/-- **Ribes–Zalesskii, Exercise 2.11.4.** Arithmetic Frobenius is a
topological generator of the Galois group over a finite field. -/
theorem topologicallyGenerates_frobenius :
    Generation.TopologicallyGenerates ({frobeniusAlgEquivOfAlgebraic k Ω} : Set Gal(Ω/k)) := by
  have := isGalois_of_finite_base k Ω
  let H := Subgroup.zpowers (frobeniusAlgEquivOfAlgebraic k Ω)
  let J : ClosedSubgroup Gal(Ω/k) := ⟨H.topologicalClosure, H.isClosed_topologicalClosure⟩
  have h : fixedField J.toSubgroup = ⊥ :=
    bot_unique ((fixedField_le H.le_topologicalClosure).trans_eq (fixedField_zpowers_frobenius k Ω))
  rw [Generation.TopologicallyGenerates, ← Subgroup.zpowers_eq_closure]
  change J.toSubgroup = ⊤
  rw [← InfiniteGalois.fixingSubgroup_fixedField J, h, fixingSubgroup_bot]

/-- In an infinite extension this explicit subgroup is not closed.
In particular it witnesses the failure of the Galois correspondence
for arbitrary abstract subgroups. -/
theorem not_isClosed_zpowers_frobenius [Infinite Ω] :
    ¬ IsClosed (Subgroup.zpowers (frobeniusAlgEquivOfAlgebraic k Ω) : Set Gal(Ω/k)) := by
  intro hc
  have := isGalois_of_finite_base k Ω
  let H := Subgroup.zpowers (frobeniusAlgEquivOfAlgebraic k Ω)
  have ht := topologicallyGenerates_frobenius k Ω
  rw [Generation.TopologicallyGenerates, ← Subgroup.zpowers_eq_closure] at ht
  have h : (⊤ : Subgroup Gal(Ω/k)) ≤ H := ht ▸ H.topologicalClosure_minimal le_rfl hc
  have hs : Function.Surjective ((↑) : H → Gal(Ω/k)) := fun σ ↦ ⟨⟨σ, h trivial⟩, rfl⟩
  rcases finite_or_uncountable Gal(Ω/k) with hfin | hun
  · have := IsGalois.finiteDimensional_of_finite k Ω
    have : Finite Ω := Module.finite_of_finite k
    exact not_finite Ω
  · exact not_countable hs.countable

end ProCGroups
