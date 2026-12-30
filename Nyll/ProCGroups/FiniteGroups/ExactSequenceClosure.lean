/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.FiniteGroups.ProductClosure
public import Nyll.ProCGroups.FiniteGroups.SubdirectExtensions
public import Mathlib.Algebra.Exact.Basic

/-!
# Extension closure and short exact sequences

Ribes–Zalesskii, §2.1. Closure under extensions can be expressed either
using normal subgroups or by using short exact sequences. In particular
it implies closure under finite direct products in a class containing the
trivial group.
-/

@[expose] public section

namespace ProCGroups.FiniteGroupClass

universe u

variable {C : FiniteGroupClass.{u}}

/-- Extension closure in terms of arbitrary short exact sequences. -/
theorem extensionClosed_iff_shortExact :
    ExtensionClosed C ↔ ∀ {K G H : Type u} [Group K] [Group G] [Group H]
      (f : K →* G) (g : G →* H), Function.Injective f → Function.MulExact f g →
      Function.Surjective g → C K → C H → C G := by
  constructor
  · intro h K G H _ _ _ f g hi he hs hK hH
    have heq := MonoidHom.mulExact_iff.mp he
    exact h.of_ker hs (C.mem_of_mulEquiv
      ((MonoidHom.ofInjective hi).trans (MulEquiv.subgroupCongr heq.symm)) hK) hH
  · intro h G _ N _ hN hQ
    refine h N.subtype (QuotientGroup.mk' N) N.subtype_injective ?_
      (QuotientGroup.mk'_surjective N) hN hQ
    rw [MonoidHom.mulExact_iff, QuotientGroup.ker_mk', Subgroup.subtype_range]

/-- Binary products are split extensions. -/
theorem ExtensionClosed.prod (hE : ExtensionClosed C)
    {A B : Type u} [Group A] [Group B] (hA : C A) (hB : C B) : C (A × B) := by
  refine extensionClosed_iff_shortExact.mp hE (MonoidHom.inr A B) (MonoidHom.fst A B)
    (fun _ _ h ↦ congrArg Prod.snd h) ?_ Prod.fst_surjective hB hA
  rintro ⟨a, b⟩
  constructor
  · intro h
    exact ⟨b, Prod.ext (show 1 = a from h.symm) rfl⟩
  · rintro ⟨x, hx⟩
    exact (congrArg Prod.fst hx).symm

/-- A class closed under extensions and containing the trivial group
is closed under finite products. -/
theorem ExtensionClosed.finiteProductClosed (hE : ExtensionClosed C)
    (h₁ : ContainsTrivialQuotients C) : FiniteProductClosed C := by
  intro ι _ G _ hG
  exact finiteProductClosed_of_prod h₁ (fun hA hB ↦ hE.prod hA hB) hG

end ProCGroups.FiniteGroupClass
