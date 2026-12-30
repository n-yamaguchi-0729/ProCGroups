/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.FreeProC.Lifting.EpimorphismClasses
public import Nyll.ProCGroups.FreeProC.Subdirect.StepKernel
public import Nyll.ProCGroups.ProC.Subgroups.Closed

/-!
# Admissibility and quotient transitions
-/

@[expose] public section

namespace ProCGroups.FreeProC.Characterization

open LocalWeight ProC

universe u

namespace EpimorphismClass

/-- All continuous epimorphisms between pro-`C` groups form an admissible
class for every formation `C`. -/
theorem admissible_proC {C : FiniteGroupClass.{u}} (hC : C.Formation) :
    (proC C).Admissible := by
  constructor
  · have ht : HasOpenNormalBasisInClass C PUnit :=
      HasOpenNormalBasisInClass.of_finite_discrete hC.quotientClosed hC.one_mem
    exact ⟨ProfiniteGrp.of PUnit, ProfiniteGrp.of PUnit, ContinuousMonoidHom.id PUnit,
      Function.surjective_id, ht, ht⟩
  · intro A _ _ _ _ _ _ B _ _ _ _ _ _ α hα he N _ hc _
    have hq := HasOpenNormalBasisInClass.of_surjective hC he.1
      (ContinuousMonoidHom.quotientMk N) (QuotientGroup.mk'_surjective N)
    exact ⟨⟨he.1, hq⟩, hq, he.2⟩

namespace Admissible

variable {E : EpimorphismClass.{u}} (hE : E.Admissible)
    {A : Type u} [Group A] [TopologicalSpace A] [IsTopologicalGroup A]
    [CompactSpace A] [T2Space A] [TotallyDisconnectedSpace A]
    {B : Type u} [Group B] [TopologicalSpace B] [IsTopologicalGroup B]
    [CompactSpace B] [T2Space B] [TotallyDisconnectedSpace B]
    {α : A →ₜ* B} {M N : Subgroup A} [M.Normal] [N.Normal]

include hE

/-- Any transition between two quotients below the kernel of a
member of `E` belongs to `E`. -/
theorem mem_quotientStep (hα : Function.Surjective α) (he : E.Mem α)
    (hn : IsClosed (N : Set A)) (hk : N ≤ α.toMonoidHom.ker)
    (hm : IsClosed (M : Set A)) (hle : M ≤ N) : E.Mem (quotientStep hle) := by
  have : TotallyDisconnectedSpace (A ⧸ N) := totallyDisconnectedSpace_quotient_closedNormal N hn
  let q := ContinuousMonoidHom.quotientMk N
  have hq : E.Mem q := (hE.factor α hα he N hn hk).1
  have hmk : M ≤ q.toMonoidHom.ker := hle.trans_eq (QuotientGroup.ker_mk' N).symm
  exact (hE.factor q (QuotientGroup.mk'_surjective N) hq M hm hmk).2

/-- In the special case of finite relative index and a chief step,
the transition has finite minimal normal kernel. -/
theorem chief_quotientStep (hα : Function.Surjective α) (he : E.Mem α)
    (hn : IsClosed (N : Set A)) (hk : N ≤ α.toMonoidHom.ker)
    (hm : IsClosed (M : Set A)) (hs : IsChiefStep N M)
    (hf : Finite (N ⧸ M.subgroupOf N)) : E.chief.Mem (quotientStep hs.2.1.le) :=
  ⟨⟨hE.mem_quotientStep hα he hn hk hm hs.2.1.le,
    Finite.of_equiv _ (quotientStepKerEquiv hs.2.1.le).toEquiv⟩,
    isChiefStep_ker_quotientStep _ hs⟩

end Admissible

end EpimorphismClass

end ProCGroups.FreeProC.Characterization
