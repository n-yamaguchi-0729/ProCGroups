/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.ProC.Subgroups.Closed
public import Nyll.ProCGroups.ProC.InverseLimits.Characterizations
public import Nyll.ProCGroups.Order.ProcyclicQuotients
public import Mathlib.Algebra.Exact.Basic

/-!
# Exact extensions of pro-C groups

For a formation, extension closure of finite groups is equivalent to
extension closure of pro-C groups among profinite groups. The forward
direction works with any exact pair whose second map is surjective.
-/

@[expose] public section

namespace ProCGroups.ProC

universe u

variable {C : FiniteGroupClass.{u}}

/-- **Ribes–Zalesskii, Proposition 2.2.1(e).** In an exact sequence
K → E → H → 1 of profinite groups with K and H pro-C, E is pro-C
provided C is an extension-closed formation. -/
theorem HasProCPresentation.of_exact (hC : C.Formation) (hE : C.ExtensionClosed)
    {K E H : Type u} [Group K] [Group E] [Group H]
    [TopologicalSpace K] [TopologicalSpace E] [TopologicalSpace H]
    [IsTopologicalGroup K] [IsTopologicalGroup E] [IsTopologicalGroup H]
    [CompactSpace E] [T2Space E] [TotallyDisconnectedSpace E]
    (f : K →ₜ* E) (g : E →ₜ* H) (he : Function.MulExact f g) (hs : Function.Surjective g)
    (hK : HasProCPresentation C K) (hH : HasProCPresentation C H) :
    HasProCPresentation C E := by
  obtain ⟨hk, ht, hd⟩ := hK.profinite
  have := hH.profinite.2.1
  have hr : HasOpenNormalBasisInClass C g.toMonoidHom.ker := by
    rw [MonoidHom.mulExact_iff.mp (show Function.MulExact f.toMonoidHom g.toMonoidHom from he)]
    exact HasOpenNormalBasisInClass.range hC.isomClosed hC.quotientClosed
      (hK.basis hC.quotientClosed) f
  have e := ContinuousMonoidHom.quotientContinuousMulEquivOfSurjective g hs rfl
  exact (hasProCPresentation_iff_basis hC).mpr <|
    HasOpenNormalBasisInClass.extension hC.isomClosed hC.quotientClosed hE _
      (ContinuousMonoidHom.isClosed_ker g) hr
      ((hH.basis hC.quotientClosed).ofContinuousMulEquiv e.symm)

/-- Extension closure of a formation can be checked on the corresponding
class of profinite groups. -/
theorem extensionClosed_iff_proC (hC : C.Formation) :
    C.ExtensionClosed ↔ ∀ {E : Type u} [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
      [CompactSpace E] [T2Space E] [TotallyDisconnectedSpace E]
      (N : Subgroup E) [N.Normal] (_ : IsClosed (N : Set E)),
      HasProCPresentation C N → HasProCPresentation C (E ⧸ N) → HasProCPresentation C E := by
  constructor
  · intro hE E _ _ _ _ _ _ N _ hn hN hQ
    exact (hasProCPresentation_iff_basis hC).mpr <|
      HasOpenNormalBasisInClass.extension hC.isomClosed hC.quotientClosed hE N hn
        (hN.basis hC.quotientClosed) (hQ.basis hC.quotientClosed)
  intro h E _ N hn hN hQ
  have := C.finite hN
  have := C.finite hQ
  have : Finite E := Finite.of_subgroup_quotient N
  let : TopologicalSpace E := ⊥
  have : DiscreteTopology E := ⟨rfl⟩
  have hp := h N (isClosed_discrete _)
    ((hasProCPresentation_iff_basis hC).mpr <|
      HasOpenNormalBasisInClass.of_finite_discrete hC.quotientClosed hN)
    ((hasProCPresentation_iff_basis hC).mpr <|
      HasOpenNormalBasisInClass.of_finite_discrete hC.quotientClosed hQ)
  let U : OpenNormalSubgroup E := ⟨⟨⊥, isOpen_discrete _⟩, inferInstance⟩
  exact C.mem_of_mulEquiv QuotientGroup.quotientBot
    ((hp.basis hC.quotientClosed).quotient_mem hC U)

end ProCGroups.ProC
