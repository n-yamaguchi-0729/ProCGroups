/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.GroupTheory.IsSubnormal
public import Mathlib.SetTheory.Ordinal.Arithmetic
public import Mathlib.Topology.Algebra.Group.Subgroup
public import Mathlib.Topology.Algebra.ContinuousMonoidHom

/-!
# Accessible subgroups of topological groups

An accessible subgroup is reached by a descending transfinite chain of
closed subgroups. Successor steps are normal inclusions and limit steps
are intersections. Inverse images preserve these conditions directly.
-/

@[expose] public section

namespace ProCGroups.NormalSubgroups

open _root_.Subgroup Order Ordinal

universe u

variable {G : Type u} [Group G] [TopologicalSpace G] {H : Subgroup G}

/-- An accessible chain from G to H of ordinal length μ, indexed from
zero. Only stages up to and including μ are constrained. -/
structure AccessibleChain (H : Subgroup G) (μ : Ordinal.{u}) where
  /-- The successive terms of the chain. -/
  series : Ordinal.{u} → Subgroup G
  /-- The first term is the whole group. -/
  start : series 0 = ⊤
  /-- The final term is the given subgroup. -/
  finish : series μ = H
  /-- Every term is closed. -/
  closed : ∀ i, i ≤ μ → IsClosed (series i : Set G)
  /-- The chain is descending. -/
  descending : ∀ ⦃i j⦄, i ≤ j → j ≤ μ → series j ≤ series i
  /-- Each successor is normal in its predecessor. -/
  normal : ∀ i, i < μ → ((series (i + 1)).subgroupOf (series i)).Normal
  /-- At a limit ordinal the chain is continuous from above. -/
  limit : ∀ i, i ≤ μ → IsSuccLimit i →
    series i = ⨅ j : Set.Iio i, series j.val

/-- Accessibility as in Ribes–Zalesskii, §8.3. -/
def IsAccessible (H : Subgroup G) : Prop :=
  ∃ μ : Ordinal.{u}, Nonempty (AccessibleChain H μ)

/-- Every accessible subgroup is closed. -/
theorem IsAccessible.isClosed (h : IsAccessible H) : IsClosed (H : Set G) := by
  obtain ⟨μ, ⟨s⟩⟩ := h
  rw [← s.finish]
  exact s.closed μ le_rfl

variable {K : Type u} [Group K] [TopologicalSpace K]

/-- Pulling back an accessible chain is possible even when the
continuous homomorphism has nonclosed image. -/
def AccessibleChain.comap {μ : Ordinal.{u}} (s : AccessibleChain H μ)
    (f : K →ₜ* G) : AccessibleChain (H.comap f.toMonoidHom) μ where
  series i := (s.series i).comap f.toMonoidHom
  start := by rw [s.start, comap_top]
  finish := by rw [s.finish]
  closed i hi := (s.closed i hi).preimage f.continuous
  descending _ _ hij hj := comap_mono (s.descending hij hj)
  normal i hi := by
    have hle := s.descending (show i ≤ i + 1 from le_self_add) (succ_le_iff.mpr hi)
    have hn := (normal_subgroupOf_iff_le_normalizer hle).mp (s.normal i hi)
    exact normal_subgroupOf_of_le_normalizer
      ((comap_mono hn).trans (le_normalizer_comap f.toMonoidHom))
  limit i hi hl := by rw [s.limit i hi hl, comap_iInf]

/-- Continuous preimages preserve accessibility. -/
theorem IsAccessible.comap (h : IsAccessible H) (f : K →ₜ* G) :
    IsAccessible (H.comap f.toMonoidHom) := by
  obtain ⟨μ, ⟨s⟩⟩ := h
  exact ⟨μ, ⟨s.comap f⟩⟩

/-- **Ribes–Zalesskii, Proposition 8.3.1(b).** The intersection of an
accessible subgroup with any subgroup L is accessible inside L. -/
theorem IsAccessible.subgroupOf (h : IsAccessible H) (L : Subgroup G) :
    IsAccessible (H.subgroupOf L) :=
  h.comap (⟨L.subtype, continuous_subtypeVal⟩ : L →ₜ* G)

end ProCGroups.NormalSubgroups
