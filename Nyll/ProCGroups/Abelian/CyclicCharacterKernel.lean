/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.Abelian.MaximalAbelianProP
public import Nyll.ProCGroups.ProC.OpenNormalSubgroups.Basic
public import Mathlib.GroupTheory.Index
public import Mathlib.Topology.Instances.ZMod

/-!
# The original inverse image of a prime character kernel

This construction retains the chosen character of the actual abelian pro-p quotient. Its
index follows from surjectivity of the canonical quotient map.
-/

@[expose] public section

namespace ProCGroups.Abelian

variable (p : ℕ) [Fact p.Prime]
variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

/-- The open normal inverse image of the kernel of the chosen prime character. -/
noncomputable def abelianPrimeCharacterKernel
    (χ : AbelianProPQuotient p G →ₜ* Multiplicative (ZMod p)) : OpenNormalSubgroup G :=
  ProC.OpenNormalSubgroup.ker (χ.comp (AbelianProPQuotient.mk p G))

/-- Membership records the actual original character value. -/
theorem mem_abelianPrimeCharacterKernel
    (χ : AbelianProPQuotient p G →ₜ* Multiplicative (ZMod p)) (g : G) :
    g ∈ abelianPrimeCharacterKernel p χ ↔ χ (AbelianProPQuotient.mk p G g) = 1 :=
  Iff.rfl

/-- Every chosen surjective prime character gives index exactly p. -/
theorem abelianPrimeCharacterKernel_index
    (χ : AbelianProPQuotient p G →ₜ* Multiplicative (ZMod p))
    (hχ : Function.Surjective χ) : (abelianPrimeCharacterKernel p χ).toSubgroup.index = p := by
  let f := χ.comp (AbelianProPQuotient.mk p G)
  have hf : Function.Surjective f := hχ.comp (AbelianProPQuotient.surjective_mk p G)
  change f.toMonoidHom.ker.index = p
  rw [Subgroup.index_ker, f.toMonoidHom.range_eq_top_of_surjective hf, Subgroup.card_top]
  simp only [Nat.card_eq_fintype_card, Fintype.card_multiplicative, ZMod.card]

end ProCGroups.Abelian
