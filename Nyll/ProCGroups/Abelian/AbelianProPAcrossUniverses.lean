/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.Abelian.MaximalAbelianProP
public import Nyll.ProCGroups.Abelian.PrimaryBoundaryRelations

/-! # The abelian pro-p quotient for codomains in another universe -/

@[expose] public section

noncomputable section

open ProCGroups.ProC

namespace ProCGroups.Abelian.AbelianProPQuotient

universe u v

variable (p : ℕ) [Fact p.Prime]
  {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {A : Type v} [CommGroup A] [TopologicalSpace A] [IsTopologicalGroup A] [T2Space A]

/-- A continuous map to an abelian pro-p group in any universe factors
through the original maximal abelian pro-p quotient. -/
def liftAcrossUniverses
    (f : G →ₜ* A) (hA : HasOpenNormalBasisInClass (FiniteGroupClass.pGroup p) A) :
    AbelianProPQuotient p G →ₜ* A :=
  let a := TopologicalAbelianization.lift f
  QuotientGroup.liftₜ _ a (primaryResidual_le_proP_kernel p hA a)

/-- The descended map retains the values on the original group. -/
theorem liftAcrossUniverses_apply_mk
    (f : G →ₜ* A) (hA : HasOpenNormalBasisInClass (FiniteGroupClass.pGroup p) A) (x : G) :
    liftAcrossUniverses p f hA (mk p G x) = f x := rfl

/-- The original kernel is killed regardless of the target universe. -/
theorem kernel_le_ker_acrossUniverses
    (f : G →ₜ* A) (hA : HasOpenNormalBasisInClass (FiniteGroupClass.pGroup p) A) :
    kernel p G ≤ f.toMonoidHom.ker := by
  intro x hx
  change f x = 1
  rw [← liftAcrossUniverses_apply_mk p f hA, (mem_kernel p G).mp hx, map_one]

end ProCGroups.Abelian.AbelianProPQuotient
