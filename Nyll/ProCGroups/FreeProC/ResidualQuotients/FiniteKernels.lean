/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.FreeProC.ResidualQuotients.Epimorphisms

/-!
# Testing the residual core by finite quotients
-/

@[expose] public section

namespace ProCGroups.ProC

open FiniteGroupClass

universe u

variable {C : FiniteGroupClass.{u}} (hC : C.Formation)
    {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G]

attribute [local instance] proCResidualCore_isClosed residualQuotient_totallyDisconnectedSpace

include hC

/-- **Ribes–Zalesskii, Lemma 3.4.1(a).** The closed normal subgroups
containing the residual core are exactly the kernels of pro-`C` quotients. -/
theorem proCResidualCore_le_iff_proCQuotient (K : Subgroup G) [K.Normal]
    (hc : IsClosed (K : Set G)) :
    proCResidualCore C G ≤ K ↔ HasOpenNormalBasisInClass C (G ⧸ K) := by
  refine ⟨?_, proCResidualCore_le_of_proCQuotient K hc⟩
  intro h
  let q := ContinuousMonoidHom.quotientMk K
  have hk : proCResidualCore C G ≤ q.toMonoidHom.ker :=
    fun x hx ↦ (QuotientGroup.eq_one_iff _).mpr (h hx)
  let g := QuotientGroup.liftₜ _ q hk
  have hs : Function.Surjective g := by
    intro y
    obtain ⟨x, rfl⟩ := QuotientGroup.mk'_surjective K y
    exact ⟨_, QuotientGroup.liftₜ_apply_mk _ _ _ x⟩
  exact HasOpenNormalBasisInClass.of_surjective hC
    (proCResidualCoreQuotient_hasOpenNormalBasisInClass hC) g hs

/-- Membership can be tested using only continuous epimorphisms to
finite discrete members of an arbitrary formation. -/
theorem mem_proCResidualCore_iff_finite_epimorphisms (x : G) :
    x ∈ proCResidualCore C G ↔
      ∀ (Q : Type u) [Group Q] [TopologicalSpace Q] [DiscreteTopology Q],
        C Q → ∀ f : G →ₜ* Q, Function.Surjective f → f x = 1 := by
  constructor
  · intro h Q _ _ _ hQ f hs
    have : Finite Q := C.finite hQ
    exact proCResidualCore_le_ker_of_epimorphism f hs
      (HasOpenNormalBasisInClass.of_finite_discrete hC.quotientClosed hQ) h
  · intro h
    let R := proCResidualCore C G
    apply (QuotientGroup.eq_one_iff x).mp
    apply (proCResidualCoreQuotient_hasOpenNormalBasisInClass hC
      (G := G)).eq_one_of_mem_all_openNormalSubgroupInClass
    intro U
    let f := U.quotientProj.comp (ContinuousMonoidHom.quotientMk R)
    have hs : Function.Surjective f := U.quotientProj_surjective.comp
      (QuotientGroup.mk'_surjective R)
    exact OpenNormalSubgroupInClass.quotientProj_eq_one_iff.mp (h _ U.property f hs)

/-- The residual core is the intersection of the open normal subgroups
with quotient in the formation. -/
theorem proCResidualCore_eq_iInf_openNormalSubgroupInClass :
    proCResidualCore C G =
      ⨅ U : OpenNormalSubgroupInClass C G, U.val.toOpenSubgroup.toSubgroup := by
  ext x
  rw [Subgroup.mem_iInf, mem_proCResidualCore_iff_finite_epimorphisms hC]
  constructor
  · exact fun h U ↦ OpenNormalSubgroupInClass.quotientProj_eq_one_iff.mp
      (h _ U.property _ U.quotientProj_surjective)
  · intro h Q _ _ _ hQ f hs
    have ho : IsOpen (f.toMonoidHom.ker : Set G) :=
      (isOpen_discrete ({1} : Set Q)).preimage f.continuous
    let U : OpenNormalSubgroup G := ⟨⟨_, ho⟩, inferInstanceAs f.toMonoidHom.ker.Normal⟩
    exact h ⟨U, C.mem_of_mulEquiv
      (QuotientGroup.quotientKerEquivOfSurjective f.toMonoidHom hs).symm hQ⟩

end ProCGroups.ProC
