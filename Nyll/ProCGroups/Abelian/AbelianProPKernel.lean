/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.Abelian.MaximalAbelianProP
public import Nyll.ProCGroups.Abelian.TopologicalAbelianizationKernel
public import Nyll.ProCGroups.FiniteGroups.PGroupFormation
public import Nyll.ProCGroups.ProC.MaximalQuotients.UniversalProperty
public import Nyll.ProCGroups.ProC.Quotients.ClosedNormal

/-! # Kernels of surjections on maximal abelian pro-p quotients -/

@[expose] public section

noncomputable section

open ProCGroups ProCGroups.ProC ProCGroups.Abelian

namespace ProCGroups.Abelian.AbelianProPQuotient

universe u

/-- A continuous surjection has the expected kernel after the actual maximal
abelian pro-p construction. -/
theorem ker_map_of_surjective
    (p : ℕ) [Fact p.Prime]
    {G H : Type u} [Group G] [Group H]
    [TopologicalSpace G] [TopologicalSpace H]
    [IsTopologicalGroup G] [IsTopologicalGroup H]
    [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G]
    [T2Space H]
    (f : G →ₜ* H) (hf : Function.Surjective f) :
    (map p f).toMonoidHom.ker = f.toMonoidHom.ker.map (mk p G).toMonoidHom := by
  let A := TopologicalAbelianization G
  let B := TopologicalAbelianization H
  let R : Subgroup A := proCResidualCore (FiniteGroupClass.pGroup p) A
  let S : Subgroup B := proCResidualCore (FiniteGroupClass.pGroup p) B
  let a := TopologicalAbelianization.map f
  have : TotallyDisconnectedSpace A :=
    totallyDisconnectedSpace_quotient_closedNormal
      (Subgroup.closedCommutator G) (Subgroup.isClosed_closedCommutator G)
  have hR : R.map a.toMonoidHom = S :=
    map_proCResidualCore_eq_of_surjective (FiniteGroupClass.pGroup_fullFormation p)
      a.toMonoidHom a.continuous
      (TopologicalAbelianization.surjective_map_of_surjective f hf)
      (proCResidualCoreQuotient_hasOpenNormalBasisInClass
        (FiniteGroupClass.pGroup_formation p))
  have hk : (map p f).toMonoidHom.ker =
      (S.comap a.toMonoidHom).map (QuotientGroup.mk' R) :=
    QuotientGroup.ker_map R S a.toMonoidHom (Subgroup.map_le_iff_le_comap.mp hR.le)
  rw [hk, ← hR, Subgroup.comap_map_eq, Subgroup.map_sup,
    QuotientGroup.map_mk'_self, bot_sup_eq,
    TopologicalAbelianization.ker_map_of_surjective f hf, Subgroup.map_map]
  rfl

end ProCGroups.Abelian.AbelianProPQuotient
