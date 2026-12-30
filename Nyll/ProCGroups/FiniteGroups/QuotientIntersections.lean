/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.FiniteGroups.BinarySubdirectProducts
public import Mathlib.Data.Fintype.Pi

/-!
# Intersections of kernels and finite subdirect products

Ribes–Zalesskii, §2.1. Binary intersection closure suffices for the
subdirect product condition once the trivial group is included, since
the kernel of a map to a product is the intersection of its component
kernels.
-/

@[expose] public section

namespace ProCGroups.FiniteGroupClass

universe u

variable {C : FiniteGroupClass.{u}}

local instance {G : Type*} [Group G] {ι : Sort*} (N : ι → Subgroup G)
    [hn : ∀ i, (N i).Normal] : (⨅ i, N i).Normal :=
  Subgroup.normal_iInf_normal hn

/-- Iterate the two-quotient condition over a finite family. -/
theorem QuotientIntersectionClosed.quotient_biInf_mem
    (h : QuotientIntersectionClosed C) (h₁ : ContainsTrivialQuotients C)
    {G : Type u} [Group G] [Finite G] {ι : Type*} (N : ι → Subgroup G)
    [∀ i, (N i).Normal] (hN : ∀ i, C (G ⧸ N i)) (s : Finset ι) :
    C (G ⧸ (⨅ i ∈ s, N i)) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    apply h₁.of_subsingleton
    exact QuotientGroup.subsingleton_iff.mpr
      (top_unique (le_iInf fun i ↦ le_iInf fun hi ↦ (Finset.notMem_empty i hi).elim))
  | @insert i s _ ih =>
    exact C.mem_of_mulEquiv (QuotientGroup.quotientMulEquivOfEq (Finset.iInf_insert i s N).symm)
      (h _ _ (hN i) ih)

/-- Binary intersection closure implies finite subdirect product closure,
including subdirect products with different targets. -/
theorem QuotientIntersectionClosed.finiteSubdirectProductClosed
    (h : QuotientIntersectionClosed C) (h₁ : ContainsTrivialQuotients C) :
    FiniteSubdirectProductClosed C := by
  intro ι _ G _ A _ f hi hs hA
  classical
  have hfin (i) := finite (hA i)
  let : ∀ i, Fintype (A i) := fun _ ↦ Fintype.ofFinite _
  have : Finite G := Finite.of_injective f hi
  let g (i : ι) := (Pi.evalMonoidHom A i).comp f
  let N (i : ι) := (g i).ker
  have hN (i) : C (G ⧸ N i) :=
    C.mem_of_mulEquiv (QuotientGroup.quotientKerEquivOfSurjective (g i) (hs i)).symm (hA i)
  have he : (⨅ i ∈ Finset.univ, N i) = ⊥ := by
    apply bot_unique
    intro x hx
    apply Subgroup.mem_bot.mpr
    apply hi
    rw [map_one]
    exact funext fun i ↦ MonoidHom.mem_ker.mp
      (Subgroup.mem_iInf.mp (Subgroup.mem_iInf.mp hx i) (Finset.mem_univ i) : x ∈ N i)
  exact C.mem_of_mulEquiv
    ((QuotientGroup.quotientMulEquivOfEq he).trans QuotientGroup.quotientBot)
    (h.quotient_biInf_mem h₁ N hN Finset.univ)

/-- The two formulations of closure under finite subdirect products. -/
theorem finiteSubdirectProductClosed_iff :
    FiniteSubdirectProductClosed C ↔ ContainsTrivialQuotients C ∧ QuotientIntersectionClosed C := by
  constructor
  · intro h
    exact ⟨FiniteProductClosed.containsTrivialQuotients
      (FiniteSubdirectProductClosed.finiteProductClosed h), h.quotientIntersectionClosed⟩
  · exact fun h ↦ QuotientIntersectionClosed.finiteSubdirectProductClosed h.2 h.1

/-- A formation can equivalently be specified by quotient closure, the
two-quotient condition, and the trivial-group condition. -/
theorem formation_iff_quotientIntersectionClosed :
    Formation C ↔ QuotientClosed C ∧ ContainsTrivialQuotients C ∧ QuotientIntersectionClosed C :=
  ⟨fun h ↦ ⟨h.quotientClosed, finiteSubdirectProductClosed_iff.mp h.finiteSubdirectProductClosed⟩,
    fun h ↦ ⟨h.1, finiteSubdirectProductClosed_iff.mpr h.2⟩⟩

end ProCGroups.FiniteGroupClass
