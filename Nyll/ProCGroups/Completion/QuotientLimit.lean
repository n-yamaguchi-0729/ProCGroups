/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.Completion.QuotientCone
public import Nyll.ProCGroups.InverseSystems.GroupUniversalProperty

/-!
# Identifying a completion with the limit of the source quotients
-/

@[expose] public section

noncomputable section

namespace ProCGroups.Completion

open FiniteGroupClass ProC InverseSystems

universe u

variable {C : FiniteGroupClass.{u}} (hC : C.Formation)
    {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {F : Type u} [Group F] [TopologicalSpace F] [IsTopologicalGroup F]
    [CompactSpace F] [T2Space F] [TotallyDisconnectedSpace F]
    (hF : HasOpenNormalBasisInClass C F) {ι : G →ₜ* F} (hd : DenseRange ι)
    (π : ∀ U : OpenNormalSubgroupInClass C G, F →ₜ* G ⧸ (U.val : Subgroup G))
    (hπ : ∀ U x, π U (ι x) = U.quotientProj x)

omit [TotallyDisconnectedSpace F] in
/-- The unique extension of the quotient projections makes a dense
pro-`C` target isomorphic to the limit of the corresponding system. -/
def quotientConeEquiv :
    F ≃ₜ* (openNormalSubgroupInClassSystem C G).inverseLimit := by
  let S := openNormalSubgroupInClassSystem C G
  letI : Nonempty (OrderDual (OpenNormalSubgroupInClass C G)) :=
    ⟨OrderDual.toDual ⟨⊤, hC.containsTrivialQuotients.of_subsingleton
      QuotientGroup.subsingleton_quotient_top⟩⟩
  letI : ∀ i, T2Space (S.X i) := fun i ↦
    inferInstanceAs (T2Space (G ⧸ ((OrderDual.ofDual i).val : Subgroup G)))
  let f := S.groupLift (fun i ↦ π (OrderDual.ofDual i)) (quotientCone_compatible hd π hπ)
  have hi : Function.Injective f := by
    intro x y he
    apply quotientCone_separates hd π hπ hF
    exact fun U ↦ congrArg (S.projection (OrderDual.toDual U)) he
  have hs : Function.Surjective f := S.surjective_inverseLimitLift _
    (fun U ↦ (π (OrderDual.ofDual U)).continuous) (quotientCone_compatible hd π hπ)
    (fun U ↦ quotientCone_surjective π hπ (OrderDual.ofDual U))
    (directed_openNormalSubgroupInClass hC)
  exact ContinuousMulEquiv.ofBijectiveCompactToT2 f.toMonoidHom f.continuous ⟨hi, hs⟩

omit [TotallyDisconnectedSpace F] in
/-- The canonical comparison is characterized by its coordinates. -/
theorem quotientConeEquiv_projection (U : OpenNormalSubgroupInClass C G) (x : F) :
    (openNormalSubgroupInClassSystem C G).projection (OrderDual.toDual U)
      (quotientConeEquiv hC hF hd π hπ x) = π U x := rfl

omit [TotallyDisconnectedSpace F] in
include hC hF hd hπ in
/-- The extended projections satisfy the topological group limit property. -/
theorem quotientCone_isGroupLimit :
    (openNormalSubgroupInClassSystem C G).IsGroupLimit
      (fun i ↦ π (OrderDual.ofDual i)) :=
  InverseSystem.IsInverseLimit.isGroupLimit
    (InverseSystem.isInverseLimit_of_homeomorph (quotientConeEquiv hC hF hd π hπ).toHomeomorph
      (fun _ _ ↦ rfl))

end ProCGroups.Completion
