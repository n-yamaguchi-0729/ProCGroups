/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.ProC.Subgroups.Products
public import Nyll.ProCGroups.Order.ProcyclicQuotients

/-!
# Subdirect products described by closed normal quotients

We compare the two formulations of subdirect product in Ribes–Zalesskii,
§2.1 and apply the result to Proposition 2.2.1(c). The indexing family
may be infinite, including the empty case.
-/

@[expose] public section

namespace ProCGroups.ProC

universe u v w

variable {ι : Type u} {G : Type v} [Group G] [TopologicalSpace G] [CompactSpace G]

/-- A continuous subdirect embedding into a product of Hausdorff groups
is equivalent to a separating family of closed normal subgroups whose
quotients are the specified factors. -/
theorem subdirectProduct_iff_quotients (G : Type v) [Group G] [TopologicalSpace G]
    [CompactSpace G] (H : ι → Type w) [∀ i, Group (H i)]
    [∀ i, TopologicalSpace (H i)] [∀ i, T2Space (H i)] :
    (∃ f : G →* ∀ i, H i, Continuous f ∧ Function.Injective f ∧
      ∀ i, Function.Surjective (fun x ↦ f x i)) ↔
    ∃ (N : ι → Subgroup G) (_ : ∀ i, (N i).Normal),
      (∀ i, IsClosed (N i : Set G)) ∧ iInf N = ⊥ ∧
      ∀ i, Nonempty ((G ⧸ N i) ≃ₜ* H i) := by
  constructor
  · rintro ⟨f, hc, hi, hs⟩
    let p (i : ι) : G →ₜ* H i :=
      ⟨(Pi.evalMonoidHom H i).comp f, (continuous_apply i).comp hc⟩
    refine ⟨fun i ↦ (p i).toMonoidHom.ker, inferInstance,
      fun i ↦ ContinuousMonoidHom.isClosed_ker (p i), eq_bot_iff.mpr ?_, fun i ↦
        ⟨ContinuousMonoidHom.quotientContinuousMulEquivOfSurjective (p i) (hs i) rfl⟩⟩
    intro x hx
    exact (injective_iff_map_eq_one f).mp hi x (funext fun i ↦ Subgroup.mem_iInf.mp hx i)
  · rintro ⟨N, hn, _, hbot, he⟩
    let e (i : ι) := Classical.choice (he i)
    let p (i : ι) := (e i).toMulEquiv.toMonoidHom.comp (QuotientGroup.mk' (N i))
    refine ⟨MonoidHom.pi p, continuous_pi fun i ↦
      (e i).continuous.comp continuous_quotient_mk', (injective_iff_map_eq_one _).mpr ?_,
      fun i ↦ (e i).surjective.comp (QuotientGroup.mk'_surjective (N i))⟩
    intro x hx
    have hm : x ∈ iInf N := Subgroup.mem_iInf.mpr fun i ↦
      (QuotientGroup.eq_one_iff (N := N i) x).mp <|
        (e i).injective ((congrFun hx i).trans (map_one (e i)).symm)
    rwa [hbot, Subgroup.mem_bot] at hm

/-- A profinite group is pro-C if it has a separating family of
closed normal subgroups with pro-C quotients. -/
theorem HasOpenNormalBasisInClass.of_closedNormalQuotients
    {I : Type v} [IsTopologicalGroup G] [T2Space G] [TotallyDisconnectedSpace G]
    {C : FiniteGroupClass.{v}} (hC : C.Formation)
    (N : I → Subgroup G) [∀ i, (N i).Normal]
    (hc : ∀ i, IsClosed (N i : Set G)) (hbot : iInf N = ⊥)
    (hN : ∀ i, HasOpenNormalBasisInClass C (G ⧸ N i)) :
    HasOpenNormalBasisInClass C G := by
  obtain ⟨f, hf, hi, hs⟩ :=
    (subdirectProduct_iff_quotients G fun i ↦ G ⧸ N i).mpr
      ⟨N, inferInstance, hc, hbot, fun _ ↦ ⟨ContinuousMulEquiv.refl _⟩⟩
  exact of_subdirectProduct f hf hi hs hC hN

end ProCGroups.ProC
