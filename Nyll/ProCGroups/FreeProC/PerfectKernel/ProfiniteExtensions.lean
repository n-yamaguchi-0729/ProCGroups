/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.FreeProC.PerfectKernel.AbelianMembers
public import Nyll.ProCGroups.FreeProC.PerfectKernel.DiscreteQuotients

/-!
# Profinite extensions with abelian kernel
-/

@[expose] public section

namespace ProCGroups.ProC

open FiniteGroupClass

universe u

variable {C : FiniteGroupClass.{u}} (hC : C.Formation)
    {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G]

include hC in
/-- Closure under extensions with abelian kernel passes from the
finite formation to its profinite groups. -/
theorem HasOpenNormalBasisInClass.extension_of_abelianKernel
    (hA : C.AbelianKernelExtensionClosed) (K : Subgroup G) [K.Normal]
    (ha : ∀ x y : K, x * y = y * x)
    (hK : HasOpenNormalBasisInClass C K) (hQ : HasOpenNormalBasisInClass C (G ⧸ K)) :
    HasOpenNormalBasisInClass C G := by
  apply HasOpenNormalBasisInClass.of_allOpenNormalQuotients
  intro U
  let Q := G ⧸ (U : Subgroup G)
  let q : G →ₜ* Q := ContinuousMonoidHom.quotientMk (U : Subgroup G)
  have hs : Function.Surjective q := QuotientGroup.mk'_surjective _
  let P := K.map q.toMonoidHom
  have : P.Normal := (inferInstance : K.Normal).map _ hs
  have hle : K ≤ P.comap q.toMonoidHom := Subgroup.le_comap_map _ _
  let p : K →ₜ* P := ⟨q.toMonoidHom.subgroupMap K,
    (q.continuous.comp continuous_subtypeVal).subtype_mk _⟩
  have hp : Function.Surjective p := q.toMonoidHom.subgroupMap_surjective K
  refine hA P ⟨inferInstance, ?_⟩ (hK.mem_of_discrete_epimorphism hC p hp) ?_
  · intro x y
    obtain ⟨a, rfl⟩ := hp x
    obtain ⟨b, rfl⟩ := hp y
    rw [← map_mul, ← map_mul, ha a b]
  · let f : G ⧸ K →ₜ* Q ⧸ P := QuotientGroup.mapContinuousMonoidHom q hle
    have hf : Function.Surjective f := QuotientGroup.map_surjective_of_surjective K P _
      ((QuotientGroup.mk'_surjective P).comp hs) hle
    exact hQ.mem_of_discrete_epimorphism hC f hf

/-- The abelian groups are also unchanged on passing to profinite
groups in the extension-closed envelope of a variety. -/
theorem hasOpenNormalBasisInClass_compositionClass_iff_of_abelian
    (hV : C.Variety) (hA : C.AbelianKernelExtensionClosed) (ha : ∀ x y : G, x * y = y * x) :
    HasOpenNormalBasisInClass (compositionClass C) G ↔ HasOpenNormalBasisInClass C G := by
  refine ⟨?_, fun hG ↦ hG.mono (fun h ↦ hV.mem_compositionClass h)⟩
  intro hG
  apply HasOpenNormalBasisInClass.of_allOpenNormalQuotients
  intro U
  have hQ := hG.quotient_mem hV.compositionClass_fullFormation.melnikovFormation.formation U
  apply hA.mem_of_abelian_compositionClass
    (variety_formation hV C.isomClosed).containsTrivialQuotients hQ
  refine ⟨inferInstance, ?_⟩
  intro x y
  obtain ⟨a, rfl⟩ := QuotientGroup.mk'_surjective (U : Subgroup G) x
  obtain ⟨b, rfl⟩ := QuotientGroup.mk'_surjective (U : Subgroup G) y
  rw [← map_mul, ← map_mul, ha a b]

end ProCGroups.ProC
