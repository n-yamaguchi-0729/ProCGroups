/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.NormalSubgroups.SimpleRank.SimultaneousGenerators
public import Nyll.ProCGroups.NormalSubgroups.SimpleRank.ExtraLetters

/-!
# Families of simple quotients detected by extra generators

At a nonabelian simple target S, a kernel pulled back along a free
epimorphism can record one bit for each extra generator. The old
kernel can then be recovered because the epimorphism is surjective.
-/

@[expose] public section

namespace ProCGroups.NormalSubgroups

variable {F E : Type*} [Group F] [TopologicalSpace F] [Group E] [TopologicalSpace E]

variable {S : Type*} [Group S] [TopologicalSpace S]

/-- Pullback of an S-quotient kernel along a continuous epimorphism. -/
def simpleKernelComap (f : E →ₜ* F) (hf : Function.Surjective f)
    (K : simpleKernels S F) : simpleKernels S E :=
  ⟨K.val.comap f.toMonoidHom, (simpleProjection K).comp f,
    (simpleProjection_surjective K).comp hf, by rw [← ker_simpleProjection K]; rfl⟩

/-- Surjectivity of the map allows recovery of the kernel downstairs. -/
theorem simpleKernelComap_injective (f : E →ₜ* F) (hf : Function.Surjective f) :
    Function.Injective (simpleKernelComap (S := S) f hf) := by
  intro K L h
  exact Subtype.ext (Subgroup.comap_injective (f := f.toMonoidHom) hf (congrArg Subtype.val h))

end ProCGroups.NormalSubgroups

namespace ProCGroups.NormalSubgroups

open FreeProC Generation ProC
open scoped Cardinal

universe u

variable {C : FiniteGroupClass.{u}} {X F : Type u}
  [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F]
  [T2Space F] [TotallyDisconnectedSpace F]
  {ι : X → F} (hι : IsEpimorphicallyFreeProCGroupOnConvergingSet (C := C) X F ι)


variable {Y E : Type u} [Finite Y]
  [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [CompactSpace E]
  [T2Space E] [TotallyDisconnectedSpace E]
  {κ : Y → E} (hκ : IsEpimorphicallyFreeProCGroupOnConvergingSet (C := C) Y E κ)

variable {S : Type*} [Group S] [TopologicalSpace S]

include hι hκ

/-- The S-quotient kernels on a finite basis contain pairwise disjoint
copies of the kernel set on a smaller basis, one for each binary labelling
of the extra generators. -/
theorem simpleKernels_binary_embedding [T2Space S] [IsSimpleGroup S]
    (hn : IsNoncommutativeGroup S) (e : X ↪ Y) :
    Nonempty ((↥((Set.range e)ᶜ) → Bool) × simpleKernels S F ↪ simpleKernels S E) := by
  let D := ↥((Set.range e)ᶜ)
  obtain ⟨x, hx⟩ := exists_outside_simpleKernels S hn F
  choose f hf _ he using fun d : D → Bool ↦
    exists_surjective_prescribed_extra hι hκ e (fun z ↦ if d z then x else 1)
  have hmem (d : D → Bool) (K : simpleKernels S F) (z : D) :
      κ z.val ∈ (simpleKernelComap (f d) (hf d) K).val ↔ d z = false := by
    change f d (κ z.val) ∈ K.val ↔ _
    rw [he]
    cases d z
    · exact iff_of_true K.val.one_mem rfl
    · exact iff_of_false (hx K) (by decide)
  refine ⟨⟨fun p ↦ simpleKernelComap (f p.1) (hf p.1) p.2, ?_⟩⟩
  rintro ⟨d, K⟩ ⟨d', L⟩ h
  change simpleKernelComap (f d) (hf d) K = simpleKernelComap (f d') (hf d') L at h
  have hd : d = d' := by
    funext z
    have hz := hmem d K z
    rw [h, hmem] at hz
    cases h₁ : d z <;> cases h₂ : d' z <;> simp only [h₁, h₂] at hz <;> tauto
  subst d'
  exact Prod.ext rfl (simpleKernelComap_injective (f d) (hf d) h)

end ProCGroups.NormalSubgroups
