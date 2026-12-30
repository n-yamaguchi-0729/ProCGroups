/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.Abelian.FirstQuotientAbelianization
public import Nyll.ProCGroups.Abelian.TopologicalAbelianizationKernel
public import Nyll.ProCGroups.Topologies.ContinuousMulEquiv
public import Mathlib.Topology.Algebra.Group.Subgroup

/-!
# Original ramification quotients reconstructed from the first quotient

Closed normal generation commutes with the actual continuous surjections
between compact Hausdorff groups. After abelianization, quotienting the
original group by a closed normal subgroup is the same as quotienting its
original abelianization by the actual image of that subgroup.

These two facts transport the original ramification quotients using only a
specified first-quotient isomorphism and its preservation of the original
ramification images. The comparison retains original representatives. In
the curve application the normal subgroups are the native boundary-wild
kernels, whose first images are obtained from the recovered inertia groups.
-/

@[expose] public section

noncomputable section

namespace ProCGroups.Abelian

universe u v

/-- A continuous group equivalence transports the original subgroup
closure to the closure of the transported subgroup. -/
theorem subgroup_topologicalClosure_map_equiv
    {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {H : Type v} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    (e : G ≃ₜ* H) (S : Subgroup G) :
    S.topologicalClosure.map e.toMulEquiv.toMonoidHom =
      (S.map e.toMulEquiv.toMonoidHom).topologicalClosure := by
  apply le_antisymm
  · have hS : S.topologicalClosure ≤
        (S.map e.toMulEquiv.toMonoidHom).topologicalClosure.comap
          e.toMulEquiv.toMonoidHom := by
      apply Subgroup.topologicalClosure_minimal
      · intro g hg
        exact (Subgroup.le_topologicalClosure _) ⟨g, hg, rfl⟩
      · exact (Subgroup.isClosed_topologicalClosure _).preimage e.continuous_toFun
    rintro h ⟨g, hg, rfl⟩
    exact hS hg
  · apply Subgroup.topologicalClosure_minimal
    · exact Subgroup.map_mono (Subgroup.le_topologicalClosure S)
    · exact e.toHomeomorph.isClosedMap _ (Subgroup.isClosed_topologicalClosure S)

/-- Closed normal generation commutes with a continuous surjection from
a compact group to a Hausdorff topological group. -/
theorem map_closedNormalClosure_of_surjective
    {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
    {H : Type v} [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [T2Space H]
    (f : G →ₜ* H) (hf : Function.Surjective f) (s : Set G) :
    ((Subgroup.normalClosure s).topologicalClosure).map f.toMonoidHom =
      (Subgroup.normalClosure (f '' s)).topologicalClosure := by
  let N : Subgroup G := (Subgroup.normalClosure s).topologicalClosure
  let M : Subgroup H := (Subgroup.normalClosure (f '' s)).topologicalClosure
  have hNnormal : N.Normal := Subgroup.is_normal_topologicalClosure _
  have hMnormal : M.Normal := Subgroup.is_normal_topologicalClosure _
  have hNclosed : IsClosed (N : Set G) := Subgroup.isClosed_topologicalClosure _
  have hmapNormal : (N.map f.toMonoidHom).Normal := by
    constructor
    rintro y ⟨x, hx, rfl⟩ z
    obtain ⟨w, rfl⟩ := hf z
    refine ⟨w * x * w⁻¹, hNnormal.conj_mem x hx w, ?_⟩
    calc
      f.toMonoidHom (w * x * w⁻¹) =
          f.toMonoidHom (w * x) * f.toMonoidHom (w⁻¹) :=
        map_mul f.toMonoidHom (w * x) (w⁻¹)
      _ = (f.toMonoidHom w * f.toMonoidHom x) * (f.toMonoidHom w)⁻¹ :=
        congrArg₂ (· * ·) (map_mul f.toMonoidHom w x) (map_inv f.toMonoidHom w)
      _ = f w * f.toMonoidHom x * (f w)⁻¹ := rfl
  have hmapClosed : IsClosed (N.map f.toMonoidHom : Set H) :=
    (hNclosed.isCompact.image f.continuous_toFun).isClosed
  change N.map f.toMonoidHom = M
  apply le_antisymm
  · have hN : N ≤ M.comap f.toMonoidHom := by
      apply Subgroup.topologicalClosure_minimal
      · apply Subgroup.normalClosure_le_normal
        intro x hx
        exact (Subgroup.le_topologicalClosure _)
          (Subgroup.subset_normalClosure ⟨x, hx, rfl⟩)
      · exact (Subgroup.isClosed_topologicalClosure _).preimage f.continuous_toFun
    rintro y ⟨x, hx, rfl⟩
    exact hN hx
  · apply Subgroup.topologicalClosure_minimal
    · apply Subgroup.normalClosure_le_normal
      rintro y ⟨x, hx, rfl⟩
      exact ⟨x, (Subgroup.le_topologicalClosure _)
        (Subgroup.subset_normalClosure hx), rfl⟩
    · exact hmapClosed

section ClosedNormalQuotient

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] (N : Subgroup G) [N.Normal]
    (hN : IsClosed (N : Set G))

/-- The original abelianization of a closed normal quotient is the
quotient of the original abelianization by the actual normal-subgroup image. -/
def closedNormalQuotientAbelianizationEquiv :
    (TopologicalAbelianization G ⧸ N.map (TopologicalAbelianization.mk G)) ≃ₜ*
      TopologicalAbelianization (G ⧸ N) := by
  have : IsClosed (N : Set G) := hN
  let q : G →ₜ* (G ⧸ N) :=
    { toMonoidHom := QuotientGroup.mk' N
      continuous_toFun := QuotientGroup.continuous_mk }
  let f := TopologicalAbelianization.map q
  have hker : f.toMonoidHom.ker = N.map (TopologicalAbelianization.mk G) := by
    rw [TopologicalAbelianization.ker_map_of_surjective q
      (QuotientGroup.mk'_surjective N)]
    change (QuotientGroup.mk' N).ker.map (TopologicalAbelianization.mk G) = _
    rw [QuotientGroup.ker_mk']
  let lift := QuotientGroup.liftₜ (N.map (TopologicalAbelianization.mk G)) f hker.symm.le
  refine ContinuousMulEquiv.ofBijectiveCompactToT2 lift.toMonoidHom
    lift.continuous_toFun ⟨?_, ?_⟩
  · apply (QuotientGroup.injective_lift_iff
      (N.map (TopologicalAbelianization.mk G)) f.toMonoidHom hker.symm.le).mpr
    exact hker.symm
  · intro a
    obtain ⟨b, hb⟩ := TopologicalAbelianization.surjective_map_of_surjective q
      (QuotientGroup.mk'_surjective N) a
    exact ⟨QuotientGroup.mk' (N.map (TopologicalAbelianization.mk G)) b, hb⟩

/-- This comparison keeps the same original group representative through
both quotient projections. -/
theorem closedNormalQuotientAbelianizationEquiv_mk (g : G) :
    closedNormalQuotientAbelianizationEquiv N hN
      (QuotientGroup.mk' (N.map (TopologicalAbelianization.mk G))
        (TopologicalAbelianization.mk G g)) =
      TopologicalAbelianization.mk (G ⧸ N) (QuotientGroup.mk' N g) := rfl

end ClosedNormalQuotient

section AbelianQuotientTransport

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G]
    {H : Type v} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    [CompactSpace H]
    (N : Subgroup G) (M : Subgroup H) [N.Normal] [M.Normal]
    (hN : IsClosed (N : Set G)) (hM : IsClosed (M : Set H))
    (e : TopologicalAbelianization G ≃ₜ* TopologicalAbelianization H)
    (himage : (N.map (TopologicalAbelianization.mk G)).map
      e.toMulEquiv.toMonoidHom = M.map (TopologicalAbelianization.mk H))

/-- Transport of the original abelianized closed normal quotients only
needs preservation of the actual normal-subgroup images in the original
abelianizations. In particular, it does not assume a map of the original
nonabelian groups. -/
def closedNormalAbelianQuotientCongr :
    TopologicalAbelianization (G ⧸ N) ≃ₜ* TopologicalAbelianization (H ⧸ M) :=
  (closedNormalQuotientAbelianizationEquiv N hN).symm.trans
    ((QuotientGroup.congrₜ (N.map (TopologicalAbelianization.mk G))
      (M.map (TopologicalAbelianization.mk H)) e himage).trans
        (closedNormalQuotientAbelianizationEquiv M hM))

/-- Corresponding original abelian representatives still correspond
after passage to the actual closed normal quotients. -/
theorem closedNormalAbelianQuotientCongr_mk (g : G) (h : H)
    (hgh : e (TopologicalAbelianization.mk G g) = TopologicalAbelianization.mk H h) :
    closedNormalAbelianQuotientCongr N M hN hM e himage
      (TopologicalAbelianization.mk (G ⧸ N) (QuotientGroup.mk' N g)) =
        TopologicalAbelianization.mk (H ⧸ M) (QuotientGroup.mk' M h) := by
  rw [← closedNormalQuotientAbelianizationEquiv_mk N hN g]
  change closedNormalQuotientAbelianizationEquiv M hM
    (QuotientGroup.congrₜ (N.map (TopologicalAbelianization.mk G))
      (M.map (TopologicalAbelianization.mk H)) e himage
      ((closedNormalQuotientAbelianizationEquiv N hN).symm
        (closedNormalQuotientAbelianizationEquiv N hN
          (QuotientGroup.mk' (N.map (TopologicalAbelianization.mk G))
            (TopologicalAbelianization.mk G g))))) = _
  rw [ContinuousMulEquiv.symm_apply_apply]
  change closedNormalQuotientAbelianizationEquiv M hM
    (QuotientGroup.mk' (M.map (TopologicalAbelianization.mk H))
      (e (TopologicalAbelianization.mk G g))) = _
  rw [hgh]
  exact closedNormalQuotientAbelianizationEquiv_mk M hM h

end AbelianQuotientTransport

section FirstNormalGeneration

variable {P Q : Type u}
    [Group P] [TopologicalSpace P] [IsTopologicalGroup P] [CompactSpace P] [T2Space P]
    [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] [CompactSpace Q] [T2Space Q]
    (D : Subgroup P) (E : Subgroup Q)
    [D.Normal] [E.Normal] [CompactSpace D] [CompactSpace E]
    (e : ArithmeticFirstQuotient D ≃ₜ* ArithmeticFirstQuotient E)

/-- Preservation of the actual generator images in the first quotient
preserves the first images of their original closed normal spans. -/
theorem arithmeticFirst_closedNormalClosure_map
    (s : Set P) (t : Set Q)
    (hst : e '' (arithmeticFirstMk D '' s) = arithmeticFirstMk E '' t) :
    (((Subgroup.normalClosure s).topologicalClosure).map
      (arithmeticFirstMk D).toMonoidHom).map e.toMulEquiv.toMonoidHom =
        ((Subgroup.normalClosure t).topologicalClosure).map
          (arithmeticFirstMk E).toMonoidHom := by
  rw [map_closedNormalClosure_of_surjective (arithmeticFirstMk D)
    (QuotientGroup.mk'_surjective (arithmeticFirstKernel D))]
  have heMap :
      ((Subgroup.normalClosure (arithmeticFirstMk D '' s)).topologicalClosure).map
          e.toMulEquiv.toMonoidHom =
        (Subgroup.normalClosure (e '' (arithmeticFirstMk D '' s))).topologicalClosure :=
    map_closedNormalClosure_of_surjective
      { toMonoidHom := e.toMulEquiv.toMonoidHom
        continuous_toFun := e.continuous_toFun }
      e.surjective (arithmeticFirstMk D '' s)
  rw [heMap]
  rw [map_closedNormalClosure_of_surjective (arithmeticFirstMk E)
    (QuotientGroup.mk'_surjective (arithmeticFirstKernel E))]
  exact congrArg (fun z => (Subgroup.normalClosure z).topologicalClosure) hst

end FirstNormalGeneration

section FirstRamification

variable {P Q : Type u}
    [Group P] [TopologicalSpace P] [IsTopologicalGroup P] [CompactSpace P] [T2Space P]
    [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] [CompactSpace Q] [T2Space Q]
    (D : Subgroup P) (E : Subgroup Q)
    [D.Normal] [E.Normal] [CompactSpace D] [CompactSpace E]
    (e : ArithmeticFirstQuotient D ≃ₜ* ArithmeticFirstQuotient E)
    (N : Subgroup P) (M : Subgroup Q) [N.Normal] [M.Normal]
    (hN : IsClosed (N : Set P)) (hM : IsClosed (M : Set Q))
    (hNM : (N.map (arithmeticFirstMk D).toMonoidHom).map e.toMulEquiv.toMonoidHom =
      M.map (arithmeticFirstMk E).toMonoidHom)

/-- The original abelianized ramification quotient is reconstructed by
the first-quotient isomorphism and the recovered ramification images. -/
def arithmeticRamificationAbelianEquivOfFirst :
    TopologicalAbelianization (P ⧸ N) ≃ₜ* TopologicalAbelianization (Q ⧸ M) :=
  (closedNormalQuotientAbelianizationEquiv N hN).symm.trans
    ((QuotientGroup.congrₜ (N.map (TopologicalAbelianization.mk P))
      (M.map (TopologicalAbelianization.mk Q)) (arithmeticAbelianEquivOfFirst D E e)
      (arithmeticAbelianEquivOfFirst_subgroup_image D E e N M hNM)).trans
        (closedNormalQuotientAbelianizationEquiv M hM))

omit [T2Space P] [T2Space Q] [CompactSpace D] [CompactSpace E] in
/-- The reconstructed quotient map retains the original representatives
whenever their first-quotient representatives correspond. -/
theorem arithmeticRamificationAbelianEquivOfFirst_mk
    (g : P) (h : Q) (hgh : e (arithmeticFirstMk D g) = arithmeticFirstMk E h) :
    arithmeticRamificationAbelianEquivOfFirst D E e N M hN hM hNM
        (TopologicalAbelianization.mk (P ⧸ N) (QuotientGroup.mk' N g)) =
      TopologicalAbelianization.mk (Q ⧸ M) (QuotientGroup.mk' M h) := by
  rw [← closedNormalQuotientAbelianizationEquiv_mk N hN g]
  change closedNormalQuotientAbelianizationEquiv M hM
    (QuotientGroup.congrₜ (N.map (TopologicalAbelianization.mk P))
      (M.map (TopologicalAbelianization.mk Q)) (arithmeticAbelianEquivOfFirst D E e)
      (arithmeticAbelianEquivOfFirst_subgroup_image D E e N M hNM)
      ((closedNormalQuotientAbelianizationEquiv N hN).symm
        (closedNormalQuotientAbelianizationEquiv N hN
          (QuotientGroup.mk' (N.map (TopologicalAbelianization.mk P))
            (TopologicalAbelianization.mk P g))))) = _
  rw [ContinuousMulEquiv.symm_apply_apply]
  change closedNormalQuotientAbelianizationEquiv M hM
    (QuotientGroup.mk' (M.map (TopologicalAbelianization.mk Q))
      (arithmeticAbelianEquivOfFirst D E e (TopologicalAbelianization.mk P g))) = _
  rw [arithmeticAbelianEquivOfFirst_mk_of_first_eq D E e g h hgh]
  exact closedNormalQuotientAbelianizationEquiv_mk M hM h

end FirstRamification

end ProCGroups.Abelian
