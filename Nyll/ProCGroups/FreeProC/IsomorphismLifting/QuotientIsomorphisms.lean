/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.FreeProC.IsomorphismLifting.CommonBase

/-!
# Lifting isomorphisms of quotients of smaller weight
-/

@[expose] public section

namespace ProCGroups.FreeProC.Characterization

open LocalWeight ProC

universe u

open Order
open scoped Cardinal

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G]
    {H : Type u} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    [CompactSpace H] [T2Space H] [TotallyDisconnectedSpace H]
    [Infinite G] {E : EpimorphismClass.{u}}

namespace HasStrongLiftingProperty

variable (hE : E.Admissible) (hg : HasStrongLiftingProperty G E)
    (hh : HasStrongLiftingProperty H E) (hw : localWeight G = localWeight H)

include hE hg hh hw

/-- **Ribes–Zalesskii, Proposition 3.5.6.** Any isomorphism of the
specified small quotients lifts to an isomorphism of the two groups.
It suffices that the canonical quotient maps belong to the class.
The small weight condition is needed on just one side. -/
theorem exists_equiv_lift {M : Subgroup G} {N : Subgroup H} [M.Normal] [N.Normal]
    (hm : IsClosed (M : Set G)) (hn : IsClosed (N : Set H))
    (hl : E.Mem (ContinuousMonoidHom.quotientMk M))
    (hr : E.Mem (ContinuousMonoidHom.quotientMk N))
    (hs : localWeight (G ⧸ M) < localWeight G) (e : G ⧸ M ≃ₜ* H ⧸ N) :
    ∃ f : G ≃ₜ* H, ∀ g, QuotientGroup.mk' N (f g) = e (QuotientGroup.mk' M g) := by
  let φ : G →ₜ* H ⧸ N :=
    ⟨e.toMulEquiv.toMonoidHom.comp (QuotientGroup.mk' M),
      e.continuous.comp QuotientGroup.continuous_mk⟩
  have hφ : Function.Surjective φ := e.surjective.comp (QuotientGroup.mk'_surjective M)
  have hk : φ.toMonoidHom.ker = M :=
    (MonoidHom.ker_comp_of_injective _ e.toMulEquiv.toMonoidHom e.injective).trans
      (QuotientGroup.ker_mk' M)
  have hl' : E.AllowsKernel φ.toMonoidHom.ker := by
    rw [hk]
    exact (EpimorphismClass.allowsKernel_iff hE hm).mpr hl
  have hr' : E.AllowsKernel (QuotientGroup.mk' N).ker := by
    rw [QuotientGroup.ker_mk']
    exact (EpimorphismClass.allowsKernel_iff hE hn).mpr hr
  exact exists_equiv_over_of_allowed hE hg hh hw φ (ContinuousMonoidHom.quotientMk N) hφ
    (QuotientGroup.mk'_surjective N) hl' hr' ((localWeight_congr e).symm.trans_lt hs)

end HasStrongLiftingProperty

end ProCGroups.FreeProC.Characterization
