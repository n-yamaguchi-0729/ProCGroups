/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.Completion.CompletedImage

/-!
# Descent along quotient homomorphisms

An abstract surjection gives the quotient pro-C topology. The analogous
descent for continuous maps out of the completion only needs vanishing
on the original kernel.
-/

@[expose] public section

namespace ProCGroups.Completion

open FiniteGroupClass ProC

universe u

variable {C : FiniteGroupClass.{u}} (hC : C.Formation) {G H : Type u} [Group G] [Group H]

variable {f : G →* H} (hs : Function.Surjective f)

include hs in
/-- Surjections are open quotient maps in the full pro-\(C\) topologies. -/
theorem isOpenQuotientMap_of_surjective :
    @IsOpenQuotientMap G H (proCTopology hC G) (proCTopology hC H) f := by
  let := proCTopology hC G
  let := proCTopology hC H
  have := proCTopology_isTopologicalGroup hC G
  have := proCTopology_isTopologicalGroup hC H
  refine ⟨hs, continuous_of_surjective hC hs, ?_⟩
  rw [IsTopologicalGroup.isOpenMap_iff_nhds_one, ((proCTopology_basis hC G).map f).ge_iff]
  rintro N ⟨hn, hq⟩
  have := hn.map f hs
  refine (proCTopology_basis hC H).mem_iff.mpr ⟨N.map f, ⟨inferInstance, ?_⟩, Set.Subset.rfl⟩
  exact QuotientClosed.of_surjective hC.quotientClosed
    (QuotientGroup.map_surjective_of_surjective N (N.map f) f
      ((QuotientGroup.mk'_surjective _).comp hs) (Subgroup.le_comap_map f N)) hq

/-- Continuous maps to a pro-\(C\) group killing the original kernel
descend uniquely to the completion of the quotient. -/
theorem existsUnique_descend_completionMap {P : Type u} [Group P] [TopologicalSpace P]
    [IsTopologicalGroup P] [CompactSpace P] [T2Space P] [TotallyDisconnectedSpace P]
    (hP : HasOpenNormalBasisInClass C P) (q : proCCompletion C hC G →ₜ* P)
    (hq : ∀ x ∈ f.ker, q (canonicalHom hC G x) = 1) :
    ∃! F : proCCompletion C hC H →ₜ* P,
      F.comp (completionMap hC f (continuous_of_surjective hC hs)) = q := by
  let := proCTopology hC G
  let := proCTopology hC H
  obtain ⟨s, hs'⟩ := hs.hasRightInverse
  let d := q.toMonoidHom.comp (canonicalHom hC G)
  let g := f.liftOfRightInverse s hs' ⟨d, hq⟩
  have he (x : G) : g (f x) = q (canonicalHom hC G x) :=
    f.liftOfRightInverse_comp_apply s hs' ⟨d, hq⟩ x
  have hg : Continuous g := by
    rw [(isOpenQuotientMap_of_surjective hC hs).isQuotientMap.continuous_iff,
      show g ∘ f = q ∘ (canonicalHom hC G) from funext he]
    exact q.continuous.comp continuous_induced_dom
  let F := extend hC hP g hg
  let p := completionMap hC f (continuous_of_surjective hC hs)
  have hF : F.comp p = q := by
    apply hom_ext hC
    intro x
    change F (completionMap hC f _ (canonicalHom hC G x)) = _
    rw [completionMap_apply]
    exact (extend_apply hC hP g hg (f x)).trans (he x)
  refine ⟨F, hF, ?_⟩
  intro F' hF'
  apply ContinuousMonoidHom.ext
  intro y
  obtain ⟨x, rfl⟩ := surjective_completionMap hC hs y
  exact DFunLike.congr_fun (hF'.trans hF.symm) x

end ProCGroups.Completion
