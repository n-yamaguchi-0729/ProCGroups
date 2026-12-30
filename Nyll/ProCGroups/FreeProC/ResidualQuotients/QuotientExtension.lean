/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.FreeProC.ResidualQuotients.Epimorphisms

/-!
# Recovering a pro-`C` quotient from two successive factors
-/

@[expose] public section

namespace ProCGroups.ProC

open FiniteGroupClass

universe u

variable {C : FiniteGroupClass.{u}} (hC : C.Formation)
    {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G]

include hC in
/-- For closed normal subgroups `N ≤ K ≤ G`, if both `K/N` and
`G/K` are pro-`C`, then `G/N` is pro-`C` for any extension-closed
formation. Here `N` is given as a subgroup of `K`. -/
theorem HasOpenNormalBasisInClass.quotient_extension (hE : C.ExtensionClosed)
    (K : Subgroup G) [K.Normal] (hc : IsClosed (K : Set G))
    (N : Subgroup K) [N.Normal] [(N.map K.subtype).Normal] (hn : IsClosed (N : Set K))
    (hK : HasOpenNormalBasisInClass C (K ⧸ N)) (hG : HasOpenNormalBasisInClass C (G ⧸ K)) :
    HasOpenNormalBasisInClass C (G ⧸ N.map K.subtype) := by
  let M := N.map K.subtype
  have : CompactSpace K := hc.isClosedEmbedding_subtypeVal.compactSpace
  have hm : IsClosed (M : Set G) := (hn.isCompact.image continuous_subtypeVal).isClosed
  have := totallyDisconnectedSpace_quotient_closedNormal M hm
  let q := ContinuousMonoidHom.quotientMk M
  have hs : Function.Surjective q := QuotientGroup.mk'_surjective _
  let p := q.comp (⟨K.subtype, continuous_subtypeVal⟩ : K →ₜ* G)
  let P := p.toMonoidHom.range
  have he : K.map q.toMonoidHom = P := by
    change K.map q.toMonoidHom = (q.toMonoidHom.comp K.subtype).range
    rw [MonoidHom.range_comp, K.range_subtype]
  have : P.Normal := by
    rw [← he]
    exact (inferInstance : K.Normal).map _ hs
  have hclosed : IsClosed (P : Set (G ⧸ M)) := ContinuousMonoidHom.isClosed_range p
  have hk : q.toMonoidHom.ker ≤ K := fun x hx ↦
    Subgroup.map_subtype_le N ((QuotientGroup.eq_one_iff _).mp hx)
  have hQ := hG.ofContinuousMulEquiv (QuotientGroup.mapContinuousMulEquivOfSurjective q hs he hk)
  have hp : p.toMonoidHom.ker = N := by
    ext x
    change QuotientGroup.mk' M x.val = 1 ↔ x ∈ N
    rw [QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff]
    constructor
    · rintro ⟨y, hy, heq⟩
      exact (Subtype.ext heq : y = x) ▸ hy
    · exact fun hx ↦ ⟨x, hx, rfl⟩
  have hP : HasOpenNormalBasisInClass C P := by
    apply hK.ofContinuousMulEquiv
    apply ContinuousMonoidHom.quotientContinuousMulEquivOfSurjective
      (ContinuousMonoidHom.rangeRestrict p) p.toMonoidHom.rangeRestrict_surjective
    rw [← hp]
    ext x
    exact ⟨fun h ↦ congrArg Subtype.val (MonoidHom.mem_ker.mp h),
      fun h ↦ Subtype.ext (MonoidHom.mem_ker.mp h)⟩
  exact HasOpenNormalBasisInClass.extension C.isomClosed hC.quotientClosed hE P hclosed hP hQ

end ProCGroups.ProC
