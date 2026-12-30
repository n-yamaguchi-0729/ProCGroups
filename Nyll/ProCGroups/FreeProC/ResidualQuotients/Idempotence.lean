/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.FreeProC.ResidualQuotients.Characteristic
public import Nyll.ProCGroups.FreeProC.ResidualQuotients.FiniteKernels
public import Nyll.ProCGroups.FreeProC.ResidualQuotients.NormalImages
public import Nyll.ProCGroups.FreeProC.ResidualQuotients.QuotientExtension

/-!
# Residual idempotence for extension-closed formations

Normal-subgroup closure is needed for the equality with the
residual of an intermediate normal subgroup. Idempotence itself
only needs extension closure.
-/

@[expose] public section

namespace ProCGroups.ProC

open FiniteGroupClass

universe u

variable {C : FiniteGroupClass.{u}} (hC : C.Formation)
    {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G]

include hC in
/-- The ambient residual core is contained in the residual core of
every closed normal subgroup containing it, for extension-closed
formations. -/
theorem comap_proCResidualCore_le_of_extensionClosed (hE : C.ExtensionClosed)
    (K : Subgroup G) [K.Normal] (hc : IsClosed (K : Set G)) (hle : proCResidualCore C G ≤ K) :
    (proCResidualCore C G).comap K.subtype ≤ proCResidualCore C K := by
  have : CompactSpace K := hc.isClosedEmbedding_subtypeVal.compactSpace
  let N := proCResidualCore C K
  have hn : IsClosed (N : Set K) := proCResidualCore_isClosed C K
  have : (N.map K.subtype).Normal := proCResidualCore_map_subtype_normal hC K hc
  have hm : IsClosed (N.map K.subtype : Set G) :=
    (hn.isCompact.image continuous_subtypeVal).isClosed
  have hK := (proCResidualCore_le_iff_proCQuotient hC K hc).mp hle
  have hQ := HasOpenNormalBasisInClass.quotient_extension hC hE K hc N hn
    (proCResidualCoreQuotient_hasOpenNormalBasisInClass hC) hK
  have hs := proCResidualCore_le_of_proCQuotient _ hm hQ
  intro x hx
  obtain ⟨y, hy, he⟩ := hs (show x.val ∈ proCResidualCore C G from hx)
  exact (Subtype.ext he : y = x) ▸ hy

/-- **Ribes–Zalesskii, Lemma 3.4.1(d).** In an NE-formation a closed
normal subgroup containing the residual core has the same core. -/
theorem proCResidualCore_eq_comap_of_normal (h : C.MelnikovFormation)
    (K : Subgroup G) [K.Normal] (hc : IsClosed (K : Set G)) (hle : proCResidualCore C G ≤ K) :
    proCResidualCore C K = (proCResidualCore C G).comap K.subtype :=
  le_antisymm (proCResidualCore_normalSubgroup_le h.formation h.normalSubgroupClosed K hc)
    (comap_proCResidualCore_le_of_extensionClosed h.formation h.extensionClosed K hc hle)

include hC in
/-- Idempotence holds under extension closure alone. -/
theorem proCResidualCore_self_eq_top_of_extensionClosed (hE : C.ExtensionClosed) :
    proCResidualCore C (proCResidualCore C G) = ⊤ := by
  apply top_unique
  intro x _
  exact comap_proCResidualCore_le_of_extensionClosed hC hE _
    (proCResidualCore_isClosed C G) le_rfl x.property

include hC in
/-- **Ribes–Zalesskii, Lemma 3.4.1(e).** A pro-`C` quotient of the
residual core must be trivial for every extension-closed formation. -/
theorem eq_top_of_proCResidualCore_quotient (hE : C.ExtensionClosed)
    (L : Subgroup (proCResidualCore C G)) [L.Normal]
    (hc : IsClosed (L : Set (proCResidualCore C G)))
    (hL : HasOpenNormalBasisInClass C ((proCResidualCore C G) ⧸ L)) : L = ⊤ := by
  have h := proCResidualCore_le_of_proCQuotient L hc hL
  rw [proCResidualCore_self_eq_top_of_extensionClosed hC hE] at h
  exact top_unique h

end ProCGroups.ProC
