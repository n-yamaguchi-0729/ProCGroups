/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.Abelian.FullTateProjection
public import Nyll.ProCGroups.Abelian.FullTateModuleMap
public import Nyll.ProCGroups.Abelian.CoprimeTorsion
public import Mathlib.GroupTheory.Index
public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.GroupTheory.Coset.Card

/-!
# Endomorphisms with finite kernel on the full Tate module

An endomorphism with finite kernel induces an injection on compatible
families. At a finite torsion level its cokernel has order equal to the
kernel order, hence dividing the order of the original kernel. Compactness
then gives a common integral denominator at all primes.
-/

@[expose] public section

namespace ProCGroups.FullTateModule

variable {M : Type*} [AddCommGroup M] (f : M →+ M) [Finite f.ker]

/-- The order of the finite kernel, viewed as a positive torsion index. -/
noncomputable def kernelOrder : ℕ+ := ⟨Nat.card f.ker, Nat.card_pos⟩

/-- A finite subgroup contains no nonzero compatible torsion family. -/
theorem map_injective_of_finite_ker : Function.Injective (map f) := by
  intro x y hxy
  apply sub_eq_zero.mp
  have hmap : map f (x - y) = 0 := by rw [map_sub, hxy, sub_self]
  apply ext
  intro n
  let d := kernelOrder f
  have hmem : evaluation M (n * d) (x - y) ∈ f.ker := by
    rw [AddMonoidHom.mem_ker, ← evaluation_map, hmap, map_zero]
  have h : (d : ℕ) • evaluation M (n * d) (x - y) = 0 :=
    congrArg (fun z : f.ker => z.val) (card_nsmul_eq_zero' (x := (⟨_, hmem⟩ : f.ker)))
  rw [map_zero, ← evaluation_compatible (x - y) n d]
  exact h

variable [∀ n : ℕ+, Finite (torsionLevel M n)]

private theorem card_ker_nsmul_mem_range_torsionLevel (n : ℕ+) (y : torsionLevel M n) :
    (kernelOrder f : ℕ) • y ∈ (torsionLevelMap f n).range := by
  change Nat.card f.ker • y ∈ (torsionLevelMap f n).range
  let g := torsionLevelMap f n
  let j : g.ker →+ f.ker :=
    { toFun := fun x => ⟨x.val.val, congrArg Subtype.val (AddMonoidHom.mem_ker.mp x.property)⟩
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  have hj : Function.Injective j := by
    intro x y h
    exact Subtype.ext (Subtype.ext (congrArg (fun z : f.ker => z.val) h))
  obtain ⟨a, ha⟩ := AddSubgroup.card_dvd_of_injective j hj
  rw [ha, mul_nsmul', ← AddSubgroup.index_range (f := g)]
  exact AddSubgroup.nsmul_index_mem g.range (a • y)

/-- The cokernel on the full Tate module is killed by the actual kernel
order downstairs. This includes the residue-characteristic component. -/
theorem card_ker_nsmul_mem_range
    (hdiv : ∀ m : ℕ, m ≠ 0 → Function.Surjective (fun x : M => m • x))
    (y : FullTateModule M) : (kernelOrder f : ℕ) • y ∈ (map f).range := by
  apply mem_of_projection_mem_compact (isCompact_range (continuous_map f))
  intro n
  obtain ⟨z, hz⟩ := card_ker_nsmul_mem_range_torsionLevel f n (projection M n y)
  obtain ⟨x, hx⟩ := projection_surjective_of_divisible hdiv n z
  refine ⟨map f x, ⟨x, rfl⟩, ?_⟩
  rw [map_nsmul]
  change torsionLevelMap f n (projection M n x) = _
  rwa [hx]

end ProCGroups.FullTateModule
