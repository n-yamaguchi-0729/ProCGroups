/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.Completion.PadicCompletion
public import Nyll.ProCGroups.FreeProC.Examples.CyclicSource
public import Nyll.ProCGroups.FreeProC.PerfectKernel.DiscreteQuotients

/-!
# Free groups of rank one

The same profinite integer ring works for every formation containing
all the finite cyclic groups. This also characterizes those formations.
-/

@[expose] public section

namespace ProCGroups.FreeProC

open Completion FiniteGroupClass Generation ProC

/-- The profinite integers are free on the element one whenever all
finite cyclic groups belong to the class. -/
theorem isFree_profiniteInteger_of_cyclic {C : FiniteGroupClass.{0}}
    (hc : ∀ {Q : Type} [Group Q], cyclic Q → C Q) :
    IsFreeProCGroup (C := C) (fun _ : Unit ↦ Multiplicative.ofAdd (1 : ProfiniteInteger)) := by
  simpa only [integerMap_one] using
    (isProCCompletion_profiniteInteger_of_cyclic hc).isFree_on_generator Unit

/-- For a formation the finite cyclic condition is necessary as well. -/
theorem isFree_profiniteInteger_iff {C : FiniteGroupClass.{0}} (hC : C.Formation) :
    IsFreeProCGroup (C := C) (fun _ : Unit ↦ Multiplicative.ofAdd (1 : ProfiniteInteger)) ↔
      ∀ {Q : Type} [Group Q], cyclic Q → C Q := by
  refine ⟨?_, isFree_profiniteInteger_of_cyclic⟩
  intro h Q _ hQ
  let : TopologicalSpace Q := ⊥
  have : DiscreteTopology Q := ⟨rfl⟩
  obtain ⟨hf, hc⟩ := hQ
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := Q)
  apply h.hasOpenNormalBasisInClass.mem_of_discrete_epimorphism hC (profinitePowerHom g)
  intro q
  obtain ⟨n, rfl⟩ := Subgroup.mem_zpowers_iff.mp (hg q)
  exact ⟨_, profinitePowerHom_int g n⟩

/-- **Ribes–Zalesskii, Example 3.3.8(a).** The free profinite group of
rank one is the additive group of profinite integers. -/
theorem isFree_profiniteInteger :
    IsFreeProCGroup (C := allFinite)
      (fun _ : Unit ↦ Multiplicative.ofAdd (1 : ProfiniteInteger)) :=
  isFree_profiniteInteger_of_cyclic fun h ↦ h.1

/-- The same basis is free in the prosolvable category. -/
theorem isFree_profiniteInteger_solvable :
    IsFreeProCGroup (C := solvable)
      (fun _ : Unit ↦ Multiplicative.ofAdd (1 : ProfiniteInteger)) :=
  isFree_profiniteInteger_of_cyclic cyclic_to_solvable

/-- The same basis is free in the pronilpotent category. -/
theorem isFree_profiniteInteger_nilpotent :
    IsFreeProCGroup (C := nilpotent)
      (fun _ : Unit ↦ Multiplicative.ofAdd (1 : ProfiniteInteger)) :=
  isFree_profiniteInteger_of_cyclic cyclic_to_nilpotent

/-- The same basis is free in the proabelian category. -/
theorem isFree_profiniteInteger_abelian :
    IsFreeProCGroup (C := abelian)
      (fun _ : Unit ↦ Multiplicative.ofAdd (1 : ProfiniteInteger)) := by
  apply isFree_profiniteInteger_of_cyclic
  rintro Q _ ⟨hf, hc⟩
  exact ⟨hf, isMulCommutative_iff.mp IsCyclic.isMulCommutative⟩

/-- **Ribes–Zalesskii, Example 3.3.8(b).** The free pro-p group of rank
one is the additive group of p-adic integers. -/
theorem isFree_padicInt (p : ℕ) [Fact p.Prime] :
    IsFreeProCGroup (C := pGroup p) (fun _ : Unit ↦ Multiplicative.ofAdd (1 : ℤ_[p])) := by
  simpa only [integerMap_one] using (isProCCompletion_padicInt p).isFree_on_generator Unit

end ProCGroups.FreeProC
