/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.Abelian.MaximalAbelianProP
public import Nyll.ProCGroups.FiniteGroups.PrimeSigma
public import Nyll.ProCGroups.FiniteGroups.SigmaMonotonicity
public import Nyll.ProCGroups.Abelian.MaximalAbelianProSigma

/-! # Primary quotients separate abelian pro-Σ images -/

@[expose] public section

noncomputable section

namespace ProCGroups.Abelian

open ProCGroups.ProC

universe u

/-- A projection that preserves the actual abelian pro-ℓ quotient preserves
separation of inertia groups in the abelian pro-Σ quotient for ℓ in Σ. -/
theorem injective_abelianProSigma_images_of_primary_comparison
    {G H : Type u} [Group G] [Group H]
    [TopologicalSpace G] [TopologicalSpace H] [IsTopologicalGroup G] [IsTopologicalGroup H]
    [CompactSpace H] [T2Space H] [TotallyDisconnectedSpace H]
    {S : Type*} (I : S → Subgroup G) (q : G →ₜ* H)
    (sigma : Set ℕ) (ℓ : ℕ) [Fact ℓ.Prime] (hℓ : ℓ ∈ sigma)
    (e : AbelianProPQuotient ℓ G ≃ₜ* AbelianProPQuotient ℓ H)
    (he : ∀ g, e (AbelianProPQuotient.mk ℓ G g) = AbelianProPQuotient.mk ℓ H (q g))
    (hI : Function.Injective
      (fun s => (I s).map (AbelianProPQuotient.mk ℓ G).toMonoidHom)) :
    Function.Injective (fun s =>
      (I s).map (((AbelianProSigmaQuotient.mk sigma H).comp q).toMonoidHom)) := by
  have hB : HasOpenNormalBasisInClass (FiniteGroupClass.sigmaGroup sigma)
      (AbelianProPQuotient ℓ H) :=
    (AbelianProPQuotient.hasOpenNormalBasisInClass ℓ H).mono
      (fun {A} _ hA => FiniteGroupClass.sigmaGroup_mono (Set.singleton_subset_iff.mpr hℓ)
        ((FiniteGroupClass.sigmaGroup_singleton_iff_pGroup ℓ A).mpr hA))
  let b := AbelianProSigmaQuotient.lift sigma (AbelianProPQuotient.mk ℓ H) hB
  let a := (AbelianProSigmaQuotient.mk sigma H).comp q
  have hab : b.toMonoidHom.comp a.toMonoidHom =
      e.toMonoidHom.comp (AbelianProPQuotient.mk ℓ G).toMonoidHom := by
    ext g
    exact (he g).symm
  intro s t h
  apply hI
  apply Subgroup.map_injective (f := e.toMonoidHom) e.injective
  have hmap := congrArg (fun B : Subgroup (AbelianProSigmaQuotient sigma H) =>
    B.map b.toMonoidHom) h
  change ((I s).map a.toMonoidHom).map b.toMonoidHom =
    ((I t).map a.toMonoidHom).map b.toMonoidHom at hmap
  simpa only [Subgroup.map_map, hab] using hmap

end ProCGroups.Abelian
