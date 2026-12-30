/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.FiniteGroups.ExactSequenceClosure
public import Nyll.ProCGroups.FiniteGroups.StandardClasses

/-!
# Extensions with abelian kernel

This is the restricted closure condition of Ribes–Zalesskii, §3.4.
-/

@[expose] public section

namespace ProCGroups.FiniteGroupClass

universe u

variable {C : FiniteGroupClass.{u}}

/-- Every extension of a member of `C` by an abelian member of
`C` lies in `C`. -/
def AbelianKernelExtensionClosed (C : FiniteGroupClass.{u}) : Prop :=
  ∀ {G : Type u} [Group G] (N : Subgroup G) [N.Normal],
    abelian N → C N → C (G ⧸ N) → C G

/-- Closure under all extensions implies closure for abelian kernels. -/
theorem ExtensionClosed.abelianKernelExtensionClosed (h : C.ExtensionClosed) :
    C.AbelianKernelExtensionClosed :=
  fun N _ _ ↦ h N

/-- Surjective homomorphism formulation of the abelian extension condition. -/
theorem AbelianKernelExtensionClosed.of_ker (h : C.AbelianKernelExtensionClosed)
    {G H : Type u} [Group G] [Group H] {f : G →* H} (hf : Function.Surjective f)
    (ha : abelian f.ker) (hk : C f.ker) (hH : C H) : C G :=
  h f.ker ha hk (C.mem_of_mulEquiv (QuotientGroup.quotientKerEquivOfSurjective f hf).symm hH)

/-- Equivalent formulation using arbitrary short exact sequences. -/
theorem abelianKernelExtensionClosed_iff_shortExact :
    C.AbelianKernelExtensionClosed ↔ ∀ {A G H : Type u} [Group A] [Group G] [Group H]
      (f : A →* G) (g : G →* H), Function.Injective f → Function.MulExact f g →
      Function.Surjective g → abelian A → C A → C H → C G := by
  constructor
  · intro h A G H _ _ _ f g hi he hs ha hA hH
    let e := (MonoidHom.ofInjective hi).trans (MulEquiv.subgroupCongr
      (MonoidHom.mulExact_iff.mp he).symm)
    exact h.of_ker hs (abelian.mem_of_mulEquiv e ha) (C.mem_of_mulEquiv e hA) hH
  · intro h G _ N _ ha hn hq
    refine h N.subtype (QuotientGroup.mk' N) N.subtype_injective ?_
      (QuotientGroup.mk'_surjective N) ha hn hq
    rw [MonoidHom.mulExact_iff, QuotientGroup.ker_mk', Subgroup.subtype_range]

end ProCGroups.FiniteGroupClass
