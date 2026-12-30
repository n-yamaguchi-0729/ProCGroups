/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.CompletedGroupAlgebra.ProfiniteModules.Tensor.Map

/-!
# Additivity and surjectivity of induced tensor maps

These are some of the functorial assertions of Ribes–Zalesskii,
Proposition 5.5.3(a,b,f). The proof of surjectivity uses density of the
pure generators and compactness.
-/

@[expose] public section

noncomputable section

namespace CompletedGroupAlgebra

namespace CompletedTensor

variable {Λ : Type*} [Ring Λ]
variable {A : Type*} [AddCommGroup A] [TopologicalSpace A] [Module Λᵐᵒᵖ A]
variable [ContinuousConstSMul Λᵐᵒᵖ A] [IsTopologicalAddGroup A] [CompactSpace A]
variable [T2Space A] [TotallyDisconnectedSpace A]
variable {C : Type*} [AddCommGroup C] [TopologicalSpace C] [Module Λᵐᵒᵖ C]
variable [ContinuousConstSMul Λᵐᵒᵖ C] [IsTopologicalAddGroup C] [CompactSpace C]
variable [T2Space C] [TotallyDisconnectedSpace C]
variable {B : Type*} [AddCommGroup B] [TopologicalSpace B] [Module Λ B]
variable [CompactSpace B] [T2Space B]
variable {D : Type*} [AddCommGroup D] [TopologicalSpace D] [Module Λ D]
variable [CompactSpace D] [T2Space D]

/-- Additivity in the first homomorphism. -/
theorem map_add_left (f f' : A →L[Λᵐᵒᵖ] C) (g : B →L[Λ] D) :
    map (f + f') g = map f g + map f' g := by
  apply addHom_ext
  intro a b
  change _ = map f g (tmul Λ a b) + map f' g (tmul Λ a b)
  rw [map_tmul, map_tmul, map_tmul, add_apply, add_tmul]

/-- A zero homomorphism in the first slot induces zero. -/
theorem map_zero_left (g : B →L[Λ] D) :
    map (0 : A →L[Λᵐᵒᵖ] C) g = 0 := by
  apply addHom_ext
  intro a b
  rw [map_tmul]
  exact zero_tmul Λ _

variable [IsTopologicalAddGroup D] in
/-- Additivity in the second homomorphism. -/
theorem map_add_right (f : A →L[Λᵐᵒᵖ] C) (g g' : B →L[Λ] D) :
    map f (g + g') = map f g + map f g' := by
  apply addHom_ext
  intro a b
  change _ = map f g (tmul Λ a b) + map f g' (tmul Λ a b)
  rw [map_tmul, map_tmul, map_tmul, add_apply, tmul_add]

/-- A zero homomorphism in the second slot induces zero. -/
theorem map_zero_right (f : A →L[Λᵐᵒᵖ] C) :
    map f (0 : B →L[Λ] D) = 0 := by
  apply addHom_ext
  intro a b
  rw [map_tmul]
  exact tmul_zero Λ _

omit [T2Space A] [TotallyDisconnectedSpace A] in
/-- Surjectivity is preserved in both variables simultaneously. -/
theorem map_surjective {f : A →L[Λᵐᵒᵖ] C} {g : B →L[Λ] D}
    (hf : Function.Surjective f) (hg : Function.Surjective g) :
    Function.Surjective (map f g) := by
  have he : (map f g).toAddMonoidHom.range = ⊤ := by
    refine eq_top_of_tmul_mem (isCompact_range (map f g).continuous).isClosed ?_
    intro c d
    obtain ⟨a, rfl⟩ := hf c
    obtain ⟨b, rfl⟩ := hg d
    exact ⟨tmul Λ a b, map_tmul f g a b⟩
  exact AddMonoidHom.range_eq_top.mp he

end CompletedTensor

end CompletedGroupAlgebra
