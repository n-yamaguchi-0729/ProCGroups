/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.Completion.DenseQuotients
public import Nyll.ProCGroups.ProC.OpenNormalSubgroups.LimitPresentation

/-!
# Projections from a completion to the finite quotients of the source

A dense homomorphism determines the extensions of the quotient maps
uniquely. When these extensions exist, they are compatible and separate
the points of any pro-`C` target.
-/

@[expose] public section

namespace ProCGroups.Completion

open FiniteGroupClass ProC InverseSystems

universe u

variable {C : FiniteGroupClass.{u}}
    {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {F : Type u} [Group F] [TopologicalSpace F] [IsTopologicalGroup F]
    [CompactSpace F] [T2Space F] [TotallyDisconnectedSpace F]
    {ι : G →ₜ* F} (hd : DenseRange ι)
    (π : ∀ U : OpenNormalSubgroupInClass C G, F →ₜ* G ⧸ (U.val : Subgroup G))
    (hπ : ∀ U x, π U (ι x) = U.quotientProj x)

include hπ

omit [IsTopologicalGroup G] [IsTopologicalGroup F] [CompactSpace F] [T2Space F]
    [TotallyDisconnectedSpace F] in
/-- The extended quotient maps are surjective. -/
theorem quotientCone_surjective (U : OpenNormalSubgroupInClass C G) :
    Function.Surjective (π U) := by
  intro y
  obtain ⟨x, rfl⟩ := U.quotientProj_surjective y
  exact ⟨ι x, hπ U x⟩

include hd

omit [IsTopologicalGroup F] [CompactSpace F] [T2Space F] [TotallyDisconnectedSpace F] in
/-- The extended projections commute with the transition maps. -/
theorem quotientCone_compatible :
    (openNormalSubgroupInClassSystem C G).CompatibleMaps
      (fun U ↦ π (OrderDual.ofDual U)) := by
  intro U V h
  let q := OpenNormalSubgroupInClass.transition
    (U := OrderDual.ofDual V) (V := OrderDual.ofDual U) h
  apply hd.equalizer (q.continuous.comp (π V).continuous) (π U).continuous
  funext x
  exact (congrArg q (hπ (OrderDual.ofDual V) x)).trans
    (hπ (OrderDual.ofDual U) x).symm

omit [CompactSpace F] [TotallyDisconnectedSpace F] in
/-- The projections separate points. Pulling back a quotient of the
target gives one of the original quotient stages. -/
theorem quotientCone_separates (hF : HasOpenNormalBasisInClass C F) {x y : F}
    (he : ∀ U, π U x = π U y) : x = y := by
  apply div_eq_one.mp
  apply hF.eq_one_of_mem_all_openNormalSubgroupInClass
  intro V
  let e := quotientEquiv ι.toMonoidHom hd (openNormalSubgroup_isOpen V.val)
  let U : OpenNormalSubgroupInClass C G :=
    ⟨OpenNormalSubgroup.comap ι.toMonoidHom ι.continuous V.val,
      C.mem_of_mulEquiv e.symm V.property⟩
  have hc : Continuous (show (G ⧸ (U.val : Subgroup G)) → _ from e) :=
    continuous_of_discreteTopology
  have h : e ∘ π U = V.quotientProj := by
    apply hd.equalizer (hc.comp (π U).continuous) V.quotientProj.continuous
    funext g
    change e (π U (ι g)) = _
    rw [hπ]
    rfl
  exact OpenNormalSubgroupInClass.quotientProj_eq_quotientProj_iff.mp
    ((congrFun h x).symm.trans ((congrArg e (he U)).trans (congrFun h y)))

end ProCGroups.Completion
