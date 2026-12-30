/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.Completion.FiniteSeparation
public import Nyll.ProCGroups.Completion.NormalCores

/-!
# Detecting ambient elements by quotients of a kernel
-/

@[expose] public section

namespace ProCGroups.Completion

open FiniteGroupClass ProC

universe u

variable {C : FiniteGroupClass.{u}} (hC : C.Formation) (hE : C.ExtensionClosed)
    {G H A : Type u} [Group G] [Group H] [Group A]

include hE in
/-- Suppose `p` is an epimorphism to a group in the formation. If an
element of its kernel survives a quotient of that kernel in the
formation, it survives in the pro-`C` completion of the whole group. -/
theorem canonicalHom_ne_one_of_kernel (p : G →* H) (hp : Function.Surjective p) (hH : C H)
    (f : p.ker →* A) (hf : Function.Surjective f) (hA : C A) {w : p.ker} (hw : f w ≠ 1) :
    canonicalHom hC G w.val ≠ 1 := by
  have hd : C (G ⧸ p.ker) :=
    C.mem_of_mulEquiv (QuotientGroup.quotientKerEquivOfSurjective p hp).symm hH
  have hn : C (p.ker ⧸ f.ker) :=
    C.mem_of_mulEquiv (QuotientGroup.quotientKerEquivOfSurjective f hf).symm hA
  have hk := quotient_core_mem_of_normal hC hE hd hn
  intro he
  have hm := (canonicalHom_eq_one_iff hC).mp he _ ⟨inferInstance, hk⟩
  obtain ⟨y, hy, heq⟩ := Subgroup.normalCore_le _ hm
  have he' : y = w := Subtype.ext heq
  exact hw (he' ▸ MonoidHom.mem_ker.mp hy)

end ProCGroups.Completion
