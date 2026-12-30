/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.DirectSystems.SubgroupUnions
public import Mathlib.GroupTheory.Finiteness
public import Mathlib.GroupTheory.Torsion

/-!
# Exhaustion by finitely generated and finite abelian groups

Ribes–Zalesskii, Example 1.2.5(2). The index preorders used here are the
actual subgroups satisfying the indicated condition, ordered by inclusion.
-/

@[expose] public section

namespace ProCGroups.DirectSystems

variable (B : Type*) [AddCommGroup B]

/-- Every abelian group is the direct limit of its finitely generated
subgroups. -/
theorem isDirectLimit_finitelyGeneratedSubgroups :
    IsDirectLimit (inclusion (OrderHom.Subtype.val (fun H : AddSubgroup B ↦ IsAddFG H)))
      (fun H ↦ H.val.subtype) := by
  apply isDirectLimit_of_sup_closed
  · intro H K hH hK
    infer_instance
  · intro x
    exact AddSubgroup.isAddFG_iff_finite.mpr
      ⟨{x}, Set.finite_singleton x, (AddSubgroup.zmultiples_eq_closure x).symm⟩

/-- A torsion abelian group is the direct limit of its finite subgroups. -/
theorem isDirectLimit_finiteSubgroups (h : IsAddTorsion B) :
    IsDirectLimit (inclusion (OrderHom.Subtype.val (fun H : AddSubgroup B ↦ Finite H)))
      (fun H ↦ H.val.subtype) := by
  apply isDirectLimit_of_sup_closed
  · intro H K hH hK
    let φ : H × K → ↥(H ⊔ K) := fun z ↦
      ⟨z.1 + z.2.val, AddSubgroup.mem_sup.mpr ⟨_, z.1.property, _, z.2.property, rfl⟩⟩
    apply Finite.of_surjective φ
    intro x
    obtain ⟨y, hy, z, hz, he⟩ := AddSubgroup.mem_sup.mp x.property
    exact ⟨(⟨y, hy⟩, ⟨z, hz⟩), Subtype.ext he⟩
  · exact fun x ↦ (h x).finite_zmultiples

end ProCGroups.DirectSystems
