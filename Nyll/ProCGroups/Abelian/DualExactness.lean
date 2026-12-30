/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.Abelian.CharacterAnnihilator
public import Nyll.ProCGroups.Abelian.ContinuousCharacterExtension
public import Mathlib.Algebra.Exact.Basic

/-!
# Exactness of the Pontryagin dual

The annihilator of the range is the kernel of the dual homomorphism.
For closed maps between nonarchimedean groups, the annihilator of the
kernel is its range as well. Thus Pontryagin duality preserves and
reflects exactness, in particular on profinite groups and on discrete groups.
-/

@[expose] public section

noncomputable section

namespace ProCGroups.Duality

variable {G H K : Type*} [CommGroup G] [CommGroup H] [CommGroup K]
  [TopologicalSpace G] [TopologicalSpace H] [TopologicalSpace K]

/-- The annihilator of the trivial subgroup is the full dual. -/
theorem annihilator_bot : annihilator (⊥ : Subgroup G) = ⊤ := by
  exact top_unique fun _ _ ↦ mem_annihilator.mpr bot_le

/-- A character trivial on the entire group is trivial. -/
theorem annihilator_top : annihilator (⊤ : Subgroup G) = ⊥ := by
  exact bot_unique fun _ h ↦ PontryaginDual.ext fun x ↦ h x (Subgroup.mem_top _)

/-- Pullback vanishes exactly on characters trivial on the image. -/
theorem ker_map (f : G →ₜ* H) :
    (PontryaginDual.map f).toMonoidHom.ker = annihilator f.toMonoidHom.range := by
  ext χ
  change PontryaginDual.map f χ = 1 ↔ _
  constructor
  · intro h
    rintro _ ⟨x, rfl⟩
    exact congrArg (fun ψ : PontryaginDual G ↦ ψ x) h
  · exact fun h ↦ PontryaginDual.ext fun x ↦ h _ ⟨x, rfl⟩

/-- An epimorphism induces an injective pullback. -/
theorem injective_map_of_surjective (f : G →ₜ* H) (hf : Function.Surjective f) :
    Function.Injective (PontryaginDual.map f) := by
  apply (MonoidHom.ker_eq_bot_iff (PontryaginDual.map f).toMonoidHom).mp
  rw [ker_map, MonoidHom.range_eq_top.mpr hf, annihilator_top]

variable [NonarchimedeanGroup H]

/-- On closed maps, injectivity of pullback detects surjectivity. -/
theorem injective_map_iff (f : G →ₜ* H) (hc : IsClosedMap f) :
    Function.Injective (PontryaginDual.map f) ↔ Function.Surjective f := by
  refine ⟨fun h ↦ ?_, injective_map_of_surjective f⟩
  have he := (MonoidHom.ker_eq_bot_iff (PontryaginDual.map f).toMonoidHom).mpr h
  rw [ker_map] at he
  have hr : IsClosed (f.toMonoidHom.range : Set H) := by
    change IsClosed (Set.range f)
    rw [← Set.image_univ]
    exact hc _ isClosed_univ
  apply (MonoidHom.range_eq_top (f := f.toMonoidHom)).mp
  apply top_unique
  rw [← annihilator_le_iff hr, he]
  exact bot_le

variable [NonarchimedeanGroup G]

/-- A character factors through a closed homomorphism if and only if
it kills the kernel. -/
theorem range_map (f : G →ₜ* H) (hf : IsClosedMap f) :
    (PontryaginDual.map f).toMonoidHom.range = annihilator f.toMonoidHom.ker := by
  apply le_antisymm
  · rintro _ ⟨χ, rfl⟩
    intro x hx
    exact (congrArg χ (show f x = 1 from hx)).trans (map_one _)
  · intro χ hχ
    exact exists_character_lift_of_isClosedMap f hf χ (mem_annihilator.mp hχ)

/-- Injective closed maps give surjections of dual groups. -/
theorem surjective_map_of_injective (f : G →ₜ* H) (hc : IsClosedMap f)
    (hf : Function.Injective f) : Function.Surjective (PontryaginDual.map f) := by
  apply (MonoidHom.range_eq_top (f := (PontryaginDual.map f).toMonoidHom)).mp
  rw [range_map f hc, (MonoidHom.ker_eq_bot_iff f.toMonoidHom).mpr hf, annihilator_bot]

/-- On closed homomorphisms, surjectivity of pullback detects injectivity. -/
theorem surjective_map_iff [T2Space G] (f : G →ₜ* H) (hc : IsClosedMap f) :
    Function.Surjective (PontryaginDual.map f) ↔ Function.Injective f := by
  refine ⟨fun h ↦ ?_, surjective_map_of_injective f hc⟩
  have he := (MonoidHom.range_eq_top (f := (PontryaginDual.map f).toMonoidHom)).mpr h
  rw [range_map f hc] at he
  apply (MonoidHom.ker_eq_bot_iff f.toMonoidHom).mp
  apply bot_unique
  rw [← annihilator_le_iff (show IsClosed (↑(⊥ : Subgroup G) : Set G) from isClosed_singleton), he]
  exact le_top

omit [NonarchimedeanGroup G] in
/-- Duality reverses a pair of composable arrows while preserving exactness. -/
theorem dual_exact [NonarchimedeanGroup K] (f : G →ₜ* H) (g : H →ₜ* K) (hg : IsClosedMap g)
    (h : Function.MulExact f g) : Function.MulExact (PontryaginDual.map g)
      (PontryaginDual.map f) := by
  apply (MonoidHom.mulExact_iff (f := (PontryaginDual.map g).toMonoidHom)
    (g := (PontryaginDual.map f).toMonoidHom)).mpr
  rw [ker_map, range_map g hg,
    (MonoidHom.mulExact_iff (f := f.toMonoidHom) (g := g.toMonoidHom)).mp h]

omit [NonarchimedeanGroup G] in
/-- For closed maps to Hausdorff targets, exactness is reflected as well. -/
theorem dual_exact_iff [NonarchimedeanGroup K] [T2Space K]
    (f : G →ₜ* H) (g : H →ₜ* K) (hf : IsClosedMap f) (hg : IsClosedMap g) :
    Function.MulExact (PontryaginDual.map g) (PontryaginDual.map f) ↔
      Function.MulExact f g := by
  refine ⟨fun h ↦ ?_, dual_exact f g hg⟩
  have he := (MonoidHom.mulExact_iff (f := (PontryaginDual.map g).toMonoidHom)
    (g := (PontryaginDual.map f).toMonoidHom)).mp h
  rw [ker_map, range_map g hg] at he
  have hr : IsClosed (f.toMonoidHom.range : Set H) := by
    change IsClosed (Set.range f)
    rw [← Set.image_univ]
    exact hf _ isClosed_univ
  exact (MonoidHom.mulExact_iff (f := f.toMonoidHom) (g := g.toMonoidHom)).mpr
    (le_antisymm ((annihilator_le_iff hr).mp he.le)
      ((annihilator_le_iff (ContinuousMonoidHom.isClosed_ker g)).mp he.ge))

end ProCGroups.Duality
