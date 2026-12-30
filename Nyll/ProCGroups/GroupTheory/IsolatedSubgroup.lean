/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.FiniteGroups.ConjugateImages
public import Mathlib.GroupTheory.Subgroup.Centralizer
public import Mathlib.Algebra.Group.Subgroup.ZPowers.Basic

/-!
# Isolated subgroups and the Frobenius kernel set

Isolation here refers to intersections with conjugate subgroups.
Closedness and the Hall condition will be imposed separately for
profinite groups.
-/

@[expose] public section

namespace ProCGroups

open _root_.Subgroup

variable {G : Type*} [Group G] {H : Subgroup G} {x g : G}

/-- A nontrivial proper subgroup which has trivial intersection
with each of its conjugates by elements outside it. -/
structure IsIsolatedSubgroup (H : Subgroup G) : Prop where
  /-- The subgroup is nontrivial. -/
  ne_bot : H ≠ ⊥
  /-- The subgroup is proper. -/
  ne_top : H ≠ ⊤
  /-- A conjugator of nonidentity elements in the subgroup belongs to it. -/
  conjugator : ∀ {x g : G}, x ∈ H → x ≠ 1 → g * x * g⁻¹ ∈ H → g ∈ H

/-- The identity together with all elements outside every conjugate
of `H`. For finite isolated subgroups in finite groups, Frobenius'
theorem will show that this is a normal complement. -/
def frobeniusKernelSet (H : Subgroup G) : Set G :=
  {x | ∀ g : G, g * x * g⁻¹ ∈ H → x = 1}

/-- The identity lies in the kernel set. -/
theorem one_mem_frobeniusKernelSet (H : Subgroup G) : 1 ∈ frobeniusKernelSet H :=
  fun _ _ ↦ rfl

/-- Only the identity of the candidate kernel lies in the complement. -/
theorem eq_one_of_mem_frobeniusKernelSet (hx : x ∈ frobeniusKernelSet H) (hh : x ∈ H) :
    x = 1 := hx 1 (by rwa [one_mul, inv_one, mul_one])

/-- The candidate kernel is conjugation invariant. -/
theorem conj_mem_frobeniusKernelSet (hx : x ∈ frobeniusKernelSet H) (g : G) :
    g * x * g⁻¹ ∈ frobeniusKernelSet H := by
  intro a ha
  have he : x = 1 := hx (a * g) (by
    rw [mul_inv_rev]
    simpa only [mul_assoc] using ha)
  rw [he, mul_one, mul_inv_cancel]

/-- The kernel set is stable under inversion. -/
theorem inv_mem_frobeniusKernelSet (hx : x ∈ frobeniusKernelSet H) :
    x⁻¹ ∈ frobeniusKernelSet H := by
  intro a ha
  have he := H.inv_mem ha
  rw [mul_inv_rev, mul_inv_rev, inv_inv, inv_inv, ← mul_assoc] at he
  rw [hx a he, inv_one]

namespace IsIsolatedSubgroup

/-- The intersection formulation of isolation. -/
theorem disjoint_map (h : IsIsolatedSubgroup H) (hg : g ∉ H) :
    Disjoint H (H.map (MulAut.conj g).toMonoidHom) := by
  apply disjoint_def.mpr
  rintro _ hy ⟨x, hx, rfl⟩
  have he : x = 1 := by_contra fun hn ↦ hg (h.conjugator hx hn hy)
  rw [he, map_one]

/-- The centralizer of each nonidentity element lies inside the isolated subgroup. -/
theorem mem_of_commute (h : IsIsolatedSubgroup H) (hx : x ∈ H) (hn : x ≠ 1)
    (hc : Commute g x) : g ∈ H :=
  h.conjugator hx hn (by rw [hc.eq, mul_inv_cancel_right]; exact hx)

/-- No nonidentity power of a kernel element meets the complement,
even up to conjugacy. -/
theorem zpowers_subset (h : IsIsolatedSubgroup H) (hx : x ∈ frobeniusKernelSet H) :
    (zpowers x : Set G) ⊆ frobeniusKernelSet H := by
  intro y hy a ha
  obtain ⟨n, rfl⟩ := mem_zpowers_iff.mp hy
  change MulAut.conj a (x ^ n) ∈ H at ha
  rw [map_zpow] at ha
  by_contra hn
  have hne : (MulAut.conj a x) ^ n ≠ 1 := by
    rw [← map_zpow]
    exact fun he ↦ hn ((MulAut.conj a).injective (he.trans (map_one _).symm))
  have he := hx a (h.mem_of_commute ha hne (Commute.self_zpow _ _))
  exact hn (by rw [he, one_zpow])

end IsIsolatedSubgroup

end ProCGroups
