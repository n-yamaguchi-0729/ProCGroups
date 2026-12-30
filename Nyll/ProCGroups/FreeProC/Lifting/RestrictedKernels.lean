/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.FreeProC.Lifting.Admissible
public import Nyll.ProCGroups.FreeProC.Lifting.KernelPermanence

/-!
# Admissibility for pro-class kernel restrictions
-/

@[expose] public section

namespace ProCGroups.FreeProC.Characterization

open LocalWeight ProC

universe u

namespace EpimorphismClass

variable {C D : FiniteGroupClass.{u}}

/-- For a formation `C` and a variety `D`, the epimorphisms of
pro-`C` groups with pro-`D` kernel form an admissible class. -/
theorem admissible_proC_withProKernel (hC : C.Formation) (hD : D.Variety) :
    ((proC C).withProKernel D).Admissible := by
  have hd := FiniteGroupClass.variety_formation hD D.isomClosed
  constructor
  · have ht : HasOpenNormalBasisInClass C PUnit :=
      HasOpenNormalBasisInClass.of_finite_discrete hC.quotientClosed hC.one_mem
    let f := ContinuousMonoidHom.id PUnit.{u + 1}
    have hk : HasOpenNormalBasisInClass D f.toMonoidHom.ker :=
      HasOpenNormalBasisInClass.of_finite_discrete hd.quotientClosed
        (hd.containsTrivialQuotients.of_subsingleton inferInstance)
    exact ⟨ProfiniteGrp.of PUnit, ProfiniteGrp.of PUnit, f, Function.surjective_id, ⟨ht, ht⟩, hk⟩
  · intro A _ _ _ _ _ _ B _ _ _ _ _ _ α hα he N _ hc hle
    obtain ⟨hq, hl⟩ := (admissible_proC hC).factor α hα he.1 N hc hle
    refine ⟨⟨hq, ?_⟩, hl, ?_⟩
    · change HasOpenNormalBasisInClass D (QuotientGroup.mk' N).ker
      rw [QuotientGroup.ker_mk']
      exact he.2.of_le_isClosed hD.subgroupClosed hle hc
    · exact he.2.ker_of_factor hd (ContinuousMonoidHom.quotientMk N)
        (QuotientGroup.mk'_surjective N) _ rfl

end EpimorphismClass

end ProCGroups.FreeProC.Characterization
