/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.Profinite.Frattini
public import Nyll.ProCGroups.InverseSystems.CompatibilityAndSurjectivity

/-!
# The Frattini quotient as a limit of finite Frattini quotients

Ribes–Zalesskii, Corollary 2.8.3. The transition maps are induced by the
canonical surjections between open normal quotients. The isomorphism is
specified on representatives in the original group.
-/

@[expose] public noncomputable section

open ClassFieldTower.ProP

namespace ProCGroups.Frattini

open ProC.OpenNormalSubgroup InverseSystems OrderDual

universe u

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

/-- The Frattini quotient of a finite continuous quotient. -/
abbrev Stage (U : OpenNormalSubgroup G) :=
  (G ⧸ (U : Subgroup G)) ⧸ frattini (G ⧸ (U : Subgroup G))

/-- Projection onto the Frattini quotient of the stage at `U`. -/
def stageProjection (U : OpenNormalSubgroup G) : G →* Stage U :=
  (QuotientGroup.mk' (frattini _)).comp (quotientProj U).toMonoidHom

theorem stageProjection_surjective (U : OpenNormalSubgroup G) :
    Function.Surjective (stageProjection U) :=
  (QuotientGroup.mk'_surjective (frattini _)).comp (quotientProj_surjective U)

theorem continuous_stageProjection (U : OpenNormalSubgroup G) : Continuous (stageProjection U) :=
  QuotientGroup.continuous_mk.comp (quotientProj U).continuous

/-- Transition between the Frattini quotients of nested stages. -/
def stageMap {U V : OpenNormalSubgroup G} (h : U ≤ V) : Stage U →* Stage V :=
  QuotientGroup.map _ _ (transition (U := U) (V := V) h).toMonoidHom
    (frattini_le_comap_frattini_of_surjective (transition_surjective h))

@[simp]
theorem stageMap_projection {U V : OpenNormalSubgroup G} (h : U ≤ V) (g : G) :
    stageMap h (stageProjection U g) = stageProjection V g := rfl

variable (G)

/-- The inverse system of finite Frattini quotients indexed by refinement. -/
def quotientSystem : InverseSystem (I := (OpenNormalSubgroup G)ᵒᵈ) where
  X i := Stage (ofDual i)
  topologicalSpace _ := inferInstance
  map {_ _} h := stageMap h
  continuous_map := by
    intro i j h
    have : DiscreteTopology (Stage (ofDual j)) :=
      QuotientGroup.discreteTopology (isOpen_discrete _)
    exact continuous_of_discreteTopology
  map_id i := by
    funext x
    obtain ⟨g, rfl⟩ := stageProjection_surjective (ofDual i) x
    rfl
  map_comp := by
    intro i j k hij hjk
    funext x
    obtain ⟨g, rfl⟩ := stageProjection_surjective (ofDual k) x
    rfl

instance (i : (OpenNormalSubgroup G)ᵒᵈ) : Group ((quotientSystem G).X i) :=
  inferInstanceAs (Group (Stage (ofDual i)))

instance (i : (OpenNormalSubgroup G)ᵒᵈ) : DiscreteTopology ((quotientSystem G).X i) :=
  show DiscreteTopology (Stage (ofDual i)) from
    QuotientGroup.discreteTopology (isOpen_discrete _)

instance : IsGroupSystem (quotientSystem G) where
  map_one h := map_one (stageMap h)
  map_mul h := map_mul (stageMap h)
  map_inv h := map_inv (stageMap h)

/-- The compatible family of projections to all finite Frattini quotients. -/
def toQuotientLimit : G →* (quotientSystem G).inverseLimit where
  toFun := (quotientSystem G).inverseLimitLift
    (fun i ↦ stageProjection (ofDual i)) (fun _ _ _ ↦ rfl)
  map_one' := (quotientSystem G).ext fun i ↦ map_one (stageProjection (ofDual i))
  map_mul' x y := (quotientSystem G).ext fun i ↦ map_mul (stageProjection (ofDual i)) x y

/-- The kernel is the intersection of the preimages of finite Frattini subgroups. -/
theorem ker_toQuotientLimit : (toQuotientLimit G).ker = profiniteFrattini G := by
  ext x
  rw [MonoidHom.mem_ker, mem_profiniteFrattini_iff]
  constructor
  · intro h U
    exact (QuotientGroup.eq_one_iff _).mp
      (congrArg ((quotientSystem G).projection (toDual U)) h)
  · intro h
    apply (quotientSystem G).ext
    exact fun i ↦ (QuotientGroup.eq_one_iff _).mpr (h (ofDual i))

variable [CompactSpace G]

/-- **Ribes–Zalesskii, Corollary 2.8.3.** The Frattini quotient is the
inverse limit of the Frattini quotients of the finite continuous quotients. -/
def quotientEquivLimit :
    (G ⧸ profiniteFrattini G) ≃ₜ* (quotientSystem G).inverseLimit := by
  let S := quotientSystem G
  let p (i : (OpenNormalSubgroup G)ᵒᵈ) : G → S.X i := stageProjection (ofDual i)
  have hp (i) : Continuous (p i) := continuous_stageProjection (ofDual i)
  have hcompat : S.CompatibleMaps p := fun _ _ _ ↦ rfl
  have : Nonempty (OpenNormalSubgroup G)ᵒᵈ := ⟨toDual ⊤⟩
  have hs : Function.Surjective (toQuotientLimit G) :=
    S.surjective_inverseLimitLift p hp hcompat (fun i ↦ stageProjection_surjective (ofDual i))
      (fun i j ↦ ⟨i ⊔ j, le_sup_left, le_sup_right⟩)
  let e := QuotientGroup.liftEquiv _ hs (ker_toQuotientLimit G).symm
  have hc : Continuous e := (QuotientGroup.isQuotientMap_mk
    (G := G) (N := profiniteFrattini G)).continuous_iff.mpr
      (S.continuous_inverseLimitLift p hp hcompat)
  exact ⟨e, hc, (Continuous.homeoOfEquivCompactToT2 (f := e.toEquiv) hc).continuous_invFun⟩

@[simp]
theorem quotientEquivLimit_mk (g : G) (U : OpenNormalSubgroup G) :
    (quotientSystem G).projection (toDual U)
      (quotientEquivLimit G (QuotientGroup.mk g)) = stageProjection U g := rfl

end ProCGroups.Frattini
