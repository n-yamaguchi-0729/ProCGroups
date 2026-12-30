/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.NormalSubgroups.Accessible.ImageDetection
public import Nyll.ProCGroups.NormalSubgroups.Accessible.CountableChains

/-!
# Characterization of accessible subgroups

Accessibility of a subgroup of a profinite group is equivalent to
closedness and subnormality in all finite images. Its canonical normal
closure series thus realizes accessibility in at most ω steps.
-/

@[expose] public section

namespace ProCGroups.NormalSubgroups

open _root_.Subgroup Order Ordinal

universe u

variable {G : Type u} [Group G] [TopologicalSpace G] {H : Subgroup G}

open ProC.OpenNormalSubgroup

/-- Completing the normal closure series produces an accessible
chain of length ω for its intersection. -/
theorem accessibleChain_normalClosureSeries (H : Subgroup G) :
    Nonempty (AccessibleChain (iInf (normalClosureSeries H)) ω) :=
  exists_accessibleChain_of_sequence _ (normalClosureSeries_zero H)
    (normalClosureSeries_antitone H) (isClosed_normalClosureSeries H)
    (normalClosureSeries_normal H)

/-- **Ribes–Zalesskii, Theorem 8.3.2(c) ⇒ (a).** A subgroup equal to
the intersection of its normal closure series is accessible. -/
theorem isAccessible_of_iInf_normalClosureSeries (h : iInf (normalClosureSeries H) = H) :
    IsAccessible H :=
  ⟨ω, h ▸ accessibleChain_normalClosureSeries H⟩

variable [IsTopologicalGroup G] [CompactSpace G] [TotallyDisconnectedSpace G]

/-- **Ribes–Zalesskii, Theorem 8.3.2(a) ⇔ (b).** The finite quotient
criterion, including the necessary closedness condition. -/
theorem isAccessible_iff_subnormal_images :
    IsAccessible H ↔ IsClosed (H : Set G) ∧
      ∀ U : OpenNormalSubgroup G, (H.map (quotientProj U).toMonoidHom).IsSubnormal :=
  ⟨fun h ↦ ⟨h.isClosed, h.isSubnormal_quotient⟩,
    fun h ↦ isAccessible_of_iInf_normalClosureSeries
      (iInf_normalClosureSeries_eq_of_subnormal_images h.1 h.2)⟩

/-- **Ribes–Zalesskii, Theorem 8.3.2(a) ⇔ (c).** No closedness
hypothesis is needed in the normal closure criterion. -/
theorem isAccessible_iff_iInf_normalClosureSeries :
    IsAccessible H ↔ iInf (normalClosureSeries H) = H :=
  ⟨fun h ↦ iInf_normalClosureSeries_eq_of_subnormal_images h.isClosed h.isSubnormal_quotient,
    isAccessible_of_iInf_normalClosureSeries⟩

/-- Every accessible subgroup of a profinite group is reached by a
chain of length ω, independently of the original ordinal length. -/
theorem IsAccessible.countable_chain (h : IsAccessible H) : Nonempty (AccessibleChain H ω) :=
  (isAccessible_iff_iInf_normalClosureSeries.mp h) ▸ accessibleChain_normalClosureSeries H

/-- Every closed subnormal subgroup of a profinite group is accessible. -/
theorem isAccessible_of_isSubnormal (hc : IsClosed (H : Set G)) (h : H.IsSubnormal) :
    IsAccessible H :=
  isAccessible_iff_subnormal_images.mpr ⟨hc, fun U ↦ h.map (quotientProj_surjective U)⟩

/-- In particular a closed normal subgroup is accessible. -/
theorem isAccessible_of_normal [H.Normal] (hc : IsClosed (H : Set G)) :
    IsAccessible H :=
  isAccessible_of_isSubnormal hc (inferInstance : H.Normal).isSubnormal

end ProCGroups.NormalSubgroups
