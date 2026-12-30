/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.Categorical.ProfinitePullbacks

/-!
# Pullback of an extension along a continuous homomorphism

The kernel does not change under pullback, including its topology.
The sections of the pullback correspond to lifts of the prescribed map,
which need not be onto.
-/

@[expose] public section

noncomputable section

namespace ContinuousCohomology.EmbeddingProblem

open ProCGroups.Categorical

universe u

variable {G E B : Type u} [Group G] [Group E] [Group B]
  [TopologicalSpace G] [TopologicalSpace E] [TopologicalSpace B]
  (α : E →ₜ* B) (φ : G →ₜ* B)

/-- Identify the kernel of the projection to G with the original kernel. -/
def pullbackKernelEquiv :
    α.toMonoidHom.ker ≃ₜ* (TopologicalFiberProduct.fst φ α).toMonoidHom.ker := by
  let K := (TopologicalFiberProduct.fst φ α).toMonoidHom.ker
  let i : α.toMonoidHom.ker →ₜ* K :=
    { toFun k := ⟨⟨(1, k.val), (map_one φ).trans (show α k.val = 1 from k.property).symm⟩, rfl⟩
      map_one' := rfl
      map_mul' _ _ := Subtype.ext (Subtype.ext (Prod.ext (one_mul _).symm rfl))
      continuous_toFun := by
        apply Continuous.subtype_mk
        apply Continuous.subtype_mk
        exact continuous_const.prodMk continuous_subtypeVal }
  have h (x : K) : x.val.val.2 ∈ α.toMonoidHom.ker := by
    have hx : x.val.val.1 = 1 := x.property
    have he : φ x.val.val.1 = α x.val.val.2 := x.val.property
    change α x.val.val.2 = 1
    rw [← he, hx, map_one]
  let j : K →ₜ* α.toMonoidHom.ker :=
    { toFun x := ⟨x.val.val.2, h x⟩
      map_one' := rfl
      map_mul' _ _ := rfl
      continuous_toFun := by
        apply Continuous.subtype_mk
        exact (continuous_subtypeVal.comp continuous_subtypeVal).snd }
  exact ProCGroups.ContinuousMulEquiv.ofHomInv i j (fun _ ↦ rfl) fun x ↦
    Subtype.ext (Subtype.ext (Prod.ext (show x.val.val.1 = 1 from x.property).symm rfl))

/-- A weak solution is equivalent to a continuous homomorphic section
of the pullback extension. -/
theorem exists_lift_iff_pullback_splits :
    (∃ ψ : G →ₜ* E, α.comp ψ = φ) ↔
      ∃ s : G →ₜ* TopologicalFiberProduct.carrier φ α,
        (TopologicalFiberProduct.fst φ α).comp s = ContinuousMonoidHom.id G := by
  constructor
  · rintro ⟨ψ, hψ⟩
    let s := TopologicalFiberProduct.lift φ α (ContinuousMonoidHom.id G) ψ
      (fun g ↦ (DFunLike.congr_fun hψ g).symm)
    exact ⟨s, rfl⟩
  rintro ⟨s, hs⟩
  refine ⟨(TopologicalFiberProduct.snd φ α).comp s, ContinuousMonoidHom.ext fun g ↦ ?_⟩
  have hg : (s g).val.1 = g := DFunLike.congr_fun hs g
  have he : φ (s g).val.1 = α (s g).val.2 := (s g).property
  exact he.symm.trans (congrArg φ hg)

end ContinuousCohomology.EmbeddingProblem
