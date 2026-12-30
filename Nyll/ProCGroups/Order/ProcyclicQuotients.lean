/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.Order.ProcyclicSubgroups
public import Nyll.ProCGroups.Topologies.ContinuousMulEquiv

/-!
# Epimorphisms from procyclic groups

For a fixed procyclic source, the order of the target determines the kernel.
The induced topological isomorphism between two targets of the same order
commutes with the given quotient maps.
-/

@[expose] public section

namespace ProCGroups

variable {G H J : Type*} [Group G] [Group H] [Group J] [TopologicalSpace G]
  [TopologicalSpace H] [TopologicalSpace J] [CompactSpace G] [T2Space H] [T2Space J]

namespace ContinuousMonoidHom

/-- The topological first isomorphism theorem with an identified kernel. -/
noncomputable def quotientContinuousMulEquivOfSurjective (f : G →ₜ* H)
    (hf : Function.Surjective f) {K : Subgroup G} [K.Normal] (hk : f.toMonoidHom.ker = K) :
    (G ⧸ K) ≃ₜ* H := by
  subst K
  let e := QuotientGroup.quotientKerEquivOfSurjective f.toMonoidHom hf
  refine ContinuousMulEquiv.ofBijectiveCompactToT2 e.toMonoidHom ?_ e.bijective
  exact (QuotientGroup.isQuotientMap_mk f.toMonoidHom.ker).continuous_iff.mpr f.continuous_toFun

/-- The topological quotient equivalence agrees with the original map
on representatives. -/
theorem quotientContinuousMulEquivOfSurjective_mk (f : G →ₜ* H)
    (hf : Function.Surjective f) {K : Subgroup G} [K.Normal] (hk : f.toMonoidHom.ker = K)
    (x : G) :
    quotientContinuousMulEquivOfSurjective f hf hk (QuotientGroup.mk' K x) = f x := by
  subst K
  rfl

end ContinuousMonoidHom

namespace ProC.HasCyclicOpenNormalBasis

variable [IsTopologicalGroup G] [TotallyDisconnectedSpace G]
  [IsTopologicalGroup H] [CompactSpace H] [IsTopologicalGroup J] [CompactSpace J]

/-- Continuous epimorphisms out of a procyclic profinite group have the
same kernel exactly when their targets have the same order. -/
theorem ker_eq_iff_order_eq (hG : HasCyclicOpenNormalBasis G)
    (f : G →ₜ* H) (g : G →ₜ* J) (hf : Function.Surjective f) (hg : Function.Surjective g) :
    f.toMonoidHom.ker = g.toMonoidHom.ker ↔ supernaturalOrder H = supernaturalOrder J := by
  rw [hG.eq_iff_supernaturalIndex_eq (ContinuousMonoidHom.isClosed_ker f)
      (ContinuousMonoidHom.isClosed_ker g), supernaturalIndex_ker f hf, supernaturalIndex_ker g hg]

/-- The topological isomorphism of quotients with the same order can be
chosen to carry the image of every source element to its other image. -/
theorem exists_equiv_of_order_eq (hG : HasCyclicOpenNormalBasis G)
    (f : G →ₜ* H) (g : G →ₜ* J) (hf : Function.Surjective f) (hg : Function.Surjective g)
    (he : supernaturalOrder H = supernaturalOrder J) :
    ∃ e : H ≃ₜ* J, ∀ x : G, e (f x) = g x := by
  have hk := (hG.ker_eq_iff_order_eq f g hf hg).mpr he
  let a := ContinuousMonoidHom.quotientContinuousMulEquivOfSurjective f hf hk
  let b := ContinuousMonoidHom.quotientContinuousMulEquivOfSurjective g hg rfl
  refine ⟨a.symm.trans b, fun x ↦ ?_⟩
  have ha : a (QuotientGroup.mk' _ x) = f x :=
    ContinuousMonoidHom.quotientContinuousMulEquivOfSurjective_mk f hf hk x
  change b (a.symm (f x)) = g x
  rw [← ha, a.symm_apply_apply]
  exact ContinuousMonoidHom.quotientContinuousMulEquivOfSurjective_mk g hg rfl x

/-- A continuous quotient of a procyclic group admits a unique presentation
as the quotient by a closed subgroup. -/
theorem existsUnique_quotient [T2Space G] (hG : HasCyclicOpenNormalBasis G)
    (f : G →ₜ* H) (hf : Function.Surjective f) :
    letI := hG.isMulCommutative
    ∃! K : Subgroup G, IsClosed (K : Set G) ∧ Nonempty ((G ⧸ K) ≃ₜ* H) := by
  let := hG.isMulCommutative
  refine ⟨f.toMonoidHom.ker, ⟨ContinuousMonoidHom.isClosed_ker f,
    ⟨ContinuousMonoidHom.quotientContinuousMulEquivOfSurjective f hf rfl⟩⟩, ?_⟩
  rintro K ⟨hc, ⟨e⟩⟩
  rw [hG.eq_iff_supernaturalIndex_eq hc (ContinuousMonoidHom.isClosed_ker f),
    supernaturalIndex_ker f hf, ← supernaturalOrder_quotient]
  exact supernaturalOrder_congr e

end ProC.HasCyclicOpenNormalBasis
end ProCGroups
