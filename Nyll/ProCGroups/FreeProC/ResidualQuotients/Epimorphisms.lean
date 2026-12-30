/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.Order.ProcyclicQuotients
public import Nyll.ProCGroups.ProC.MaximalQuotients.ResidualUniversalProperty

/-!
# The residual core under continuous epimorphisms

For arbitrary formations the universal property uses epimorphisms.
This suffices to show that a quotient carries the residual core
onto the residual core of the quotient.
-/

@[expose] public section

namespace ProCGroups.ProC

open FiniteGroupClass

universe u

variable {C : FiniteGroupClass.{u}} (hC : C.Formation)
    {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G]

attribute [local instance] proCResidualCore_isClosed residualQuotient_totallyDisconnectedSpace

section

variable {H : Type u} [Group H] [TopologicalSpace H] [T2Space H]

omit [T2Space G] [TotallyDisconnectedSpace G] in
/-- Every continuous epimorphism to a Hausdorff pro-`C` group kills the
residual core. No subgroup-closure hypothesis is needed. -/
theorem proCResidualCore_le_ker_of_epimorphism (f : G →ₜ* H)
    (hf : Function.Surjective f) (hH : HasOpenNormalBasisInClass C H) :
    proCResidualCore C G ≤ f.toMonoidHom.ker := by
  apply proCResidualCore_le_of_proCQuotient _ (ContinuousMonoidHom.isClosed_ker f)
  exact hH.ofContinuousMulEquiv
    (ContinuousMonoidHom.quotientContinuousMulEquivOfSurjective f hf rfl).symm

omit [T2Space G] [TotallyDisconnectedSpace G] in
/-- Every pro-`C` epimorphism descends uniquely to the residual quotient. -/
theorem existsUnique_descend_residualQuotient (f : G →ₜ* H)
    (hf : Function.Surjective f) (hH : HasOpenNormalBasisInClass C H) :
    ∃! g : G ⧸ proCResidualCore C G →ₜ* H,
      g.comp (ContinuousMonoidHom.quotientMk _) = f := by
  let R := proCResidualCore C G
  have h := proCResidualCore_le_ker_of_epimorphism f hf hH
  refine ⟨QuotientGroup.liftₜ R f h,
    ContinuousMonoidHom.ext (QuotientGroup.liftₜ_apply_mk R f h), ?_⟩
  intro g hg
  apply ContinuousMonoidHom.ext
  intro y
  obtain ⟨x, rfl⟩ := QuotientGroup.mk'_surjective R y
  exact (DFunLike.congr_fun hg x).trans (QuotientGroup.liftₜ_apply_mk R f h x).symm

end

variable {H : Type u} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    [CompactSpace H] [T2Space H] [TotallyDisconnectedSpace H]

include hC in
/-- **Ribes–Zalesskii, Lemma 3.4.1(b).** Continuous epimorphisms carry
the residual core onto the residual core for any formation. -/
theorem map_proCResidualCore_eq_of_epimorphism (f : G →ₜ* H) (hf : Function.Surjective f) :
    (proCResidualCore C G).map f.toMonoidHom = proCResidualCore C H := by
  let R := proCResidualCore C G
  let N := R.map f.toMonoidHom
  have : N.Normal := (proCResidualCore_normal C G).map _ hf
  have hc : IsClosed (N : Set H) := (proCResidualCore_isClosed C G).isCompact.image
    f.continuous |>.isClosed
  apply le_antisymm
  · let q := ContinuousMonoidHom.quotientMk (proCResidualCore C H)
    have hs : Function.Surjective q := QuotientGroup.mk'_surjective _
    have h := proCResidualCore_le_ker_of_epimorphism (q.comp f) (hs.comp hf)
      (proCResidualCoreQuotient_hasOpenNormalBasisInClass hC)
    rintro _ ⟨x, hx, rfl⟩
    exact (QuotientGroup.eq_one_iff _).mp (h hx)
  · have hle : R ≤ N.comap f.toMonoidHom := Subgroup.le_comap_map _ _
    let g : G ⧸ R →ₜ* H ⧸ N := QuotientGroup.mapContinuousMonoidHom f hle
    have hs : Function.Surjective g := QuotientGroup.map_surjective_of_surjective R N _
      ((QuotientGroup.mk'_surjective N).comp hf) hle
    exact proCResidualCore_le_of_proCQuotient N hc
      (HasOpenNormalBasisInClass.of_surjective hC
        (proCResidualCoreQuotient_hasOpenNormalBasisInClass hC) g hs)

end ProCGroups.ProC
