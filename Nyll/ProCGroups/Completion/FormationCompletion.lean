/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.Completion.ProCTopology
public import Nyll.ProCGroups.Completion.FiniteQuotientLifts

/-!
# The pro-C completion of a group with its full pro-C topology

Continuity to a discrete target puts the kernel among the admissible
quotients. Thus the lift of a surjection suffices to extend every
continuous homomorphism, even for a non-hereditary formation.
-/

@[expose] public section

noncomputable section

namespace ProCGroups.Completion

open FiniteGroupClass ProC

universe u

variable {C : FiniteGroupClass.{u}} (hC : C.Formation)

/-- The canonical map, with the full pro-`C` topology on the source. -/
def canonicalMap (G : Type u) [Group G] :
    letI := proCTopology hC G
    G →ₜ* proCCompletion C hC G :=
  letI := proCTopology hC G
  ⟨canonicalHom hC G, continuous_induced_dom⟩

/-- A continuous homomorphism into any discrete group has image in
the formation. No finiteness assumption on the codomain is required. -/
theorem range_mem_of_continuous {G Q : Type u} [Group G] [Group Q]
    [TopologicalSpace Q] [DiscreteTopology Q] (f : G →* Q)
    (hf : @Continuous G Q (proCTopology hC G) _ f) : C f.range := by
  let := proCTopology hC G
  have hker : IsOpen (f.ker : Set G) := (isOpen_discrete {1}).preimage hf
  exact (hC.contains_ker_iff f).mp ⟨inferInstance,
    (hC.isOpenSubgroup_iff_of_normal f.ker).mp ((isOpen_proCTopology_iff hC _).mp hker)⟩

/-- **Ribes–Zalesskii, Lemma 3.2.1.** For every formation, the
constructed pro-`C` completion with its dense canonical map satisfies
the universal property for the full pro-`C` topology on the source. -/
theorem isProCCompletion_canonicalMap (G : Type u) [Group G] :
    letI := proCTopology hC G
    letI := proCTopology_isTopologicalGroup hC G
    IsProCCompletion C G (proCCompletion C hC G) (canonicalMap hC G) := by
  let := proCTopology hC G
  have := proCTopology_isTopologicalGroup hC G
  apply isProCCompletion_of_finiteQuotientLifts hC
    (ι := canonicalMap hC G) (proCCompletion C hC G).property (denseRange_canonicalHom hC G)
  intro Q _ _ _ _ _ _ f
  have hr := range_mem_of_continuous hC f.toMonoidHom f.continuous
  obtain ⟨F, ⟨_, hF⟩, _⟩ := existsUnique_lift_of_surjective hC hr
    f.toMonoidHom.rangeRestrict f.toMonoidHom.rangeRestrict_surjective
  let g := (ContinuousMonoidHom.subtype f.toMonoidHom.range).comp F
  have he (x : G) : g (canonicalHom hC G x) = f x := congrArg Subtype.val (hF x)
  refine ⟨g, ContinuousMonoidHom.ext he, ?_⟩
  intro ψ hψ
  apply DFunLike.ext
  exact congrFun ((denseRange_canonicalHom hC G).equalizer ψ.continuous g.continuous
    (funext fun x ↦ (DFunLike.congr_fun hψ x).trans (he x).symm))

/-- The lift of a continuous homomorphism defined on the abstract
source with its full pro-`C` topology. -/
def extend {G H : Type u} [Group G] [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    [CompactSpace H] [T2Space H] [TotallyDisconnectedSpace H]
    (hH : HasOpenNormalBasisInClass C H) (f : G →* H)
    (hf : @Continuous G H (proCTopology hC G) _ f) : proCCompletion C hC G →ₜ* H :=
  letI := proCTopology hC G
  letI := proCTopology_isTopologicalGroup hC G
  (isProCCompletion_canonicalMap hC G).lift hH ⟨f, hf⟩

/-- The extension agrees with the original map on the dense source. -/
theorem extend_apply {G H : Type u} [Group G] [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    [CompactSpace H] [T2Space H] [TotallyDisconnectedSpace H]
    (hH : HasOpenNormalBasisInClass C H) (f : G →* H)
    (hf : @Continuous G H (proCTopology hC G) _ f) (x : G) :
    extend hC hH f hf (canonicalHom hC G x) = f x := by
  let := proCTopology hC G
  have := proCTopology_isTopologicalGroup hC G
  exact DFunLike.congr_fun ((isProCCompletion_canonicalMap hC G).lift_spec hH ⟨f, hf⟩) x

end ProCGroups.Completion
