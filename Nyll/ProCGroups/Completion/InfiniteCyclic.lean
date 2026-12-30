/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.Completion.UniversalProperty
public import Nyll.ProCGroups.Generation.Basic

/-!
# Completion maps out of the infinite cyclic group
-/

@[expose] public section

namespace ProCGroups.Completion

open FiniteGroupClass Generation ProC

universe u

variable {C : FiniteGroupClass.{u}}
    {F : Type u} [Group F] [TopologicalSpace F] [IsTopologicalGroup F]
    [CompactSpace F] [T2Space F] [TotallyDisconnectedSpace F]
    {ι : Multiplicative ℤ →ₜ* F}

/-- A dense map out of the infinite cyclic group is a completion if
each chosen generator image in a pro-group extends continuously. -/
theorem isProCCompletion_of_generator (hF : HasOpenNormalBasisInClass C F)
    (hd : DenseRange ι)
    (hl : ∀ {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
      [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G],
      HasOpenNormalBasisInClass C G → ∀ g : G, ∃ f : F →ₜ* G,
        f (ι (Multiplicative.ofAdd 1)) = g) :
    IsProCCompletion C (Multiplicative ℤ) F ι := by
  refine ⟨hF, hd, ?_⟩
  intro G _ _ _ _ _ _ hG φ
  obtain ⟨f, hf⟩ := hl hG (φ (Multiplicative.ofAdd 1))
  have he : f.comp ι = φ :=
    ContinuousMonoidHom.toMonoidHom_injective (MonoidHom.ext_mint hf)
  refine ⟨f, he, ?_⟩
  intro g hg
  apply DFunLike.ext
  exact congrFun (hd.equalizer g.continuous f.continuous
    (funext fun x ↦ DFunLike.congr_fun (hg.trans he.symm) x))

/-- In a completion of the infinite cyclic group, a continuous
homomorphism is uniquely specified by the image of the generator. -/
theorem IsProCCompletion.existsUnique_of_generator
    (hι : IsProCCompletion C (Multiplicative ℤ) F ι)
    {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G]
    (hG : HasOpenNormalBasisInClass C G) (g : G) :
    ∃! f : F →ₜ* G, f (ι (Multiplicative.ofAdd 1)) = g := by
  let φ : Multiplicative ℤ →ₜ* G := ⟨zpowersHom G g, continuous_of_discreteTopology⟩
  have he : hι.lift hG φ (ι (Multiplicative.ofAdd 1)) = g := by
    refine (DFunLike.congr_fun (hι.lift_spec hG φ) _).trans ?_
    exact zpow_one g
  refine ⟨hι.lift hG φ, he, ?_⟩
  intro f hf
  apply hι.continuousHom_ext
  exact ContinuousMonoidHom.toMonoidHom_injective (MonoidHom.ext_mint (hf.trans he.symm))

end ProCGroups.Completion
