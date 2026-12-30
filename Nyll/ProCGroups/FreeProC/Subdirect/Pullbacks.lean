/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.FreeProC.Subdirect.Kernels
public import Nyll.ProCGroups.Categorical.AlgebraicPullbacks
public import Nyll.ProCGroups.Topologies.ContinuousMonoidHom

/-!
# Pullbacks as closed subdirect products
-/

@[expose] public section

namespace ProCGroups.FreeProC.Characterization

universe u

variable {G H : Type u} [Group G] [Group H] [TopologicalSpace G] [TopologicalSpace H]
    {R T : Subgroup (G × H)}

open Categorical

variable {Q : Type u} [Group Q]

omit [TopologicalSpace G] [TopologicalSpace H] in
/-- The first kernel of a fiber product is the first map's kernel. -/
theorem goursatFst_pullback (φ : G →* Q) (α : H →* Q) :
    (FiberProduct.subgroup φ α).goursatFst = φ.ker := by
  ext g
  rw [Subgroup.mem_goursatFst]
  change φ g = α 1 ↔ φ g = 1
  rw [map_one]

omit [TopologicalSpace G] [TopologicalSpace H] in
/-- The second kernel of a fiber product is the second map's kernel. -/
theorem goursatSnd_pullback (φ : G →* Q) (α : H →* Q) :
    (FiberProduct.subgroup φ α).goursatSnd = α.ker := by
  ext y
  rw [Subgroup.mem_goursatSnd]
  change φ 1 = α y ↔ α y = 1
  rw [map_one, eq_comm]

/-- Every embedding problem gives a closed subdirect product by taking
the fiber product of the prescribed map and the cover. -/
theorem isClosedSubdirect_pullback [TopologicalSpace Q] [T2Space Q]
    (φ : G →ₜ* Q) (α : H →ₜ* Q) (hφ : Function.Surjective φ) (hα : Function.Surjective α) :
    IsClosedSubdirect (FiberProduct.subgroup φ.toMonoidHom α.toMonoidHom) := by
  refine ⟨isClosed_eq (φ.continuous.comp continuous_fst)
    (α.continuous.comp continuous_snd), ?_, ?_⟩
  · intro g
    obtain ⟨h, hh⟩ := hα (φ g)
    exact ⟨h, hh.symm⟩
  · exact fun h ↦ hφ (α h)

end ProCGroups.FreeProC.Characterization
