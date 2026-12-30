/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.FreeProC.Pointed.Lifting

/-!
# Free pro-C groups on unpointed spaces

Adjoining one isolated point relates the universal property for
generating maps on arbitrary spaces to the pointed one.
-/

@[expose] public section

namespace ProCGroups.FreeProC

open FiniteGroupClass Generation ProC

universe u

variable {C : FiniteGroupClass.{u}} {X : Type u} [TopologicalSpace X]
    {F : Type u} [Group F] [TopologicalSpace F] [IsTopologicalGroup F]
    [CompactSpace F] [T2Space F] [TotallyDisconnectedSpace F]
    {ι : X → F}

/-- The generating-map universal property on an unpointed space,
expressed by adjoining an isolated basepoint. This works for formations
that need not be closed under subgroups. -/
def IsEpimorphicallyFreeProCGroupOnSpace (C : FiniteGroupClass.{u}) (ι : X → F) : Prop :=
  IsEpimorphicallyPointedFreeProCGroupOn (C := C) (X ⊕ PUnit) (Sum.inr .unit) F
    (Sum.elim ι (fun _ ↦ 1))

omit [TopologicalSpace X] [CompactSpace F] [T2Space F] [TotallyDisconnectedSpace F] in
/-- Sending an isolated new basepoint to the identity does not affect generation. -/
theorem generates_addBasepoint_iff {φ : X ⊕ PUnit.{u + 1} → F}
    (hb : φ (Sum.inr .unit) = 1) :
    TopologicallyGenerates (Set.range φ) ↔ TopologicallyGenerates (Set.range (φ ∘ Sum.inl)) := by
  have he : Set.range φ = insert 1 (Set.range (φ ∘ Sum.inl)) := by
    ext y
    constructor
    · rintro ⟨x | ⟨⟩, rfl⟩
      · exact Or.inr ⟨x, rfl⟩
      · exact Or.inl hb
    · rintro (rfl | ⟨x, rfl⟩)
      · exact ⟨Sum.inr .unit, hb⟩
      · exact ⟨Sum.inl x, rfl⟩
  rw [he, topologicallyGenerates_insert_one_iff]

/-- The unpointed lifting criterion obtained by removing the isolated
basepoint. It requires lifts only when the image generates the target. -/
theorem freeOnSpace_iff :
    IsEpimorphicallyFreeProCGroupOnSpace C ι ↔
      HasOpenNormalBasisInClass C F ∧ Continuous ι ∧ TopologicallyGenerates (Set.range ι) ∧
      ∀ {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
        [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G],
      HasOpenNormalBasisInClass C G → ∀ φ : X → G, Continuous φ →
        TopologicallyGenerates (Set.range φ) →
          ∃! f : F →* G, Continuous f ∧ ∀ x, f (ι x) = φ x := by
  unfold IsEpimorphicallyFreeProCGroupOnSpace
  constructor
  · intro h
    refine ⟨h.hasOpenNormalBasisInClass, h.continuous_ι.comp continuous_inl,
      (generates_addBasepoint_iff h.map_base).mp h.generates_range, ?_⟩
    intro G _ _ _ _ _ _ hG φ hc hg
    let ψ : X ⊕ PUnit.{u + 1} → G := Sum.elim φ (fun _ ↦ 1)
    have hb : ψ (Sum.inr .unit) = 1 := rfl
    obtain ⟨f, ⟨hf, he⟩, hu⟩ := h.existsUnique_lift hG ψ (hc.sumElim continuous_const)
      hb ((generates_addBasepoint_iff hb).mpr hg)
    refine ⟨f, ⟨hf, fun x ↦ he (Sum.inl x)⟩, ?_⟩
    rintro g ⟨hc', he'⟩
    exact hu g ⟨hc', Sum.forall.mpr ⟨he', fun _ ↦ map_one g⟩⟩
  · rintro ⟨hF, hc, hg, h⟩
    refine ⟨hF, hc.sumElim continuous_const, rfl,
      (generates_addBasepoint_iff rfl).mpr hg, ?_⟩
    intro G _ _ _ _ _ _ hG φ hφ hb hgen
    obtain ⟨f, ⟨hf, he⟩, hu⟩ := h hG (φ ∘ Sum.inl) (hφ.comp continuous_inl)
      ((generates_addBasepoint_iff hb).mp hgen)
    refine ⟨f, ⟨hf, Sum.forall.mpr ⟨he, ?_⟩⟩, ?_⟩
    · rintro ⟨⟩
      exact (map_one f).trans hb.symm
    · exact fun g hg' ↦ hu g ⟨hg'.1, fun x ↦ hg'.2 (Sum.inl x)⟩

/-- **Ribes–Zalesskii, Proposition 3.3.2, unpointed case.** Taking the
set of basepoints to be empty gives the free group on a space. -/
theorem Space.unpointedFree (hC : C.Formation) (X : Type u) [TopologicalSpace X] :
    IsEpimorphicallyFreeProCGroupOnSpace C (Space.generator hC (∅ : Set X)) := by
  rw [freeOnSpace_iff]
  refine ⟨(Space.groupOn hC ∅).property, Space.continuous_generator hC _,
    Space.generates_generator hC _, ?_⟩
  intro G _ _ _ _ _ _ hG φ hc hg
  exact Space.existsUnique_lift_of_generating hC _ hG φ hc (fun _ hx ↦ False.elim hx) hg

/-- For a variety the unpointed universal properties for generating
maps and for arbitrary maps agree. -/
theorem freeOnSpace_iff_free (hV : C.Variety) :
    IsEpimorphicallyFreeProCGroupOnSpace C ι ↔ IsFreeProCGroup (C := C) ι := by
  constructor
  · intro h
    obtain ⟨hF, hc, hg, _⟩ := freeOnSpace_iff.mp h
    refine ⟨hF, hc, hg, ?_⟩
    intro G _ _ _ _ _ _ hG φ hφ
    unfold IsEpimorphicallyFreeProCGroupOnSpace at h
    obtain ⟨f, he, _⟩ := h.existsUnique_lift_of_variety hG (Sum.elim φ (fun _ ↦ 1))
      (hφ.sumElim continuous_const) rfl hV
    refine ⟨f.toMonoidHom, ⟨f.continuous, fun x ↦ he (Sum.inl x)⟩, ?_⟩
    rintro g ⟨hg', he'⟩
    have eq : (⟨g, hg'⟩ : F →ₜ* G) = f := by
      apply continuousMonoidHom_ext_of_topologicallyGenerates hg
      rintro _ ⟨x, rfl⟩
      exact (he' x).trans (he (Sum.inl x)).symm
    exact congrArg ContinuousMonoidHom.toMonoidHom eq
  · intro h
    exact freeOnSpace_iff.mpr ⟨h.hasOpenNormalBasisInClass, h.continuous_ι,
      h.generates_range, fun hG φ hφ _ ↦ h.existsUnique_lift hG φ hφ⟩

end ProCGroups.FreeProC
