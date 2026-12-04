/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729).
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.CrowellExactSequence.Applications.ProPGeneratorCentralizer

/-!
# Normalizers of actual free pro-p metabelian inertia parameters

The original p-adic power subgroup of a basis generator is self-normalizing. Its abelian
coordinate separates its elements, and its centralizer was computed by the original Fox map.
A separate arithmetic lemma explains the passage to normalizers of decomposition groups once
the geometric realization is supplied.
-/

@[expose] public section

noncomputable section

namespace ProCGroups

/-- An injective commutative quotient on a one-element centralizer makes that subgroup
self-normalizing. This is the group calculation behind geometric inertia normalizers. -/
theorem normalizer_eq_of_injective_commutative_quotient
    {G A : Type*} [Group G] [CommGroup A]
    (I : Subgroup G) (q : G →* A) (hq : Set.InjOn q I.carrier)
    (x : G) (hx : x ∈ I) (hcentralizer : Subgroup.centralizer ({x} : Set G) = I) :
    Subgroup.normalizer I.carrier = I := by
  apply le_antisymm
  · intro g hg
    have hconj : g * x * g⁻¹ ∈ I :=
      (Subgroup.mem_set_normalizer_iff.mp hg x).mp hx
    have hab : q (g * x * g⁻¹) = q x := by
      rw [map_mul, map_mul, map_inv, mul_comm (q g) (q x),
        mul_assoc, mul_inv_cancel, mul_one]
    have heq : g * x * g⁻¹ = x := hq hconj hx hab
    have hcomm : g * x = x * g := by
      have h := congrArg (fun y : G => y * g) heq
      simpa only [mul_assoc, inv_mul_cancel, mul_one] using h
    exact hcentralizer ▸ Subgroup.mem_centralizer_singleton_iff.mpr hcomm
  · exact I.le_normalizer

/-- A subgroup above the full arithmetic base is the inertia normalizer when its
geometric normalizer is exactly inertia. This does not assume the arithmetic conclusion. -/
theorem arithmeticNormalizer_eq_of_geometric_normalizer
    {P Γ : Type*} [Group P] [Group Γ] (π : P →* Γ)
    (I D : Subgroup P) (hID : I ≤ D)
    (hD : D ≤ Subgroup.normalizer I.carrier)
    (hsurj : ∀ γ : Γ, ∃ d : P, d ∈ D ∧ π d = γ)
    (hgeom : (Subgroup.normalizer I.carrier).comap π.ker.subtype = I.subgroupOf π.ker) :
    Subgroup.normalizer I.carrier = D := by
  apply le_antisymm
  · intro g hg
    obtain ⟨d, hd, hπd⟩ := hsurj (π g)
    have hπ : π (g * d⁻¹) = 1 := by
      rw [map_mul, map_inv, hπd, mul_inv_cancel]
    have hnorm : g * d⁻¹ ∈ Subgroup.normalizer I.carrier :=
      (Subgroup.normalizer I.carrier).mul_mem hg
        ((Subgroup.normalizer I.carrier).inv_mem (hD hd))
    have hI : g * d⁻¹ ∈ I := by
      have hx : (⟨g * d⁻¹, hπ⟩ : π.ker) ∈
          (Subgroup.normalizer I.carrier).comap π.ker.subtype := hnorm
      rw [hgeom] at hx
      exact hx
    have hprod := D.mul_mem (hID hI) hd
    simpa only [mul_assoc, inv_mul_cancel, mul_one] using hprod
  · exact hD

end ProCGroups

namespace CrowellExactSequence

open FoxDifferential ProCGroups ProCGroups.ProC ProCGroups.FreeProC ProCGroups.Completion
open ProCGroups.FiniteStepSolvableQuotients

universe u

variable (p : ℕ) [Fact p.Prime]
variable (sourceData : EpimorphicallyFreeProCGroupOnConvergingSetData.{u, u}
  (FiniteGroupClass.pGroup p))
variable {r : ℕ} (hbasis : Cardinal.mk sourceData.basis = r)

local notation "𝓜" => MaxSolvQuot sourceData.carrier 2
local notation "𝓐" => TopologicalAbelianization sourceData.carrier

local instance : TotallyDisconnectedSpace 𝓜 :=
  ProCGroups.totallyDisconnectedSpace_quotient_closedNormal
    (topDerivedTop sourceData.carrier 2) (inferInstance : IsClosed
      (topDerivedTop sourceData.carrier 2 : Set sourceData.carrier))

local instance : TotallyDisconnectedSpace 𝓐 :=
  ProCGroups.totallyDisconnectedSpace_quotient_closedNormal
    (Subgroup.closedCommutator sourceData.carrier)
    (Subgroup.isClosed_closedCommutator sourceData.carrier)

/-- The actual closed p-adic power subgroup of a chosen metabelian basis generator. -/
def freeProPGeneratorPowerSubgroup (i : ULift.{u} (Fin r)) : Subgroup 𝓜 :=
  (padicPowerHom p (freeProPMetabelian_hasOpenNormalBasis p sourceData)
    (freeProPChosenMetabelianGenerator p sourceData hbasis i)).toMonoidHom.range

/-- The original abelian coordinate recovers a basis generator's full p-adic exponent. -/
theorem freeProPGeneratorPower_coordinate (i : ULift.{u} (Fin r)) (a : ℤ_[p]) :
    (freeProPChosenAbelianCoordinates p sourceData hbasis
      (freeProPMetabelianAbelianProjection p sourceData hbasis
        (padicPowerHom p (freeProPMetabelian_hasOpenNormalBasis p sourceData)
          (freeProPChosenMetabelianGenerator p sourceData hbasis i)
          (Multiplicative.ofAdd a))) i).toAdd = a := by
  rw [map_padicPowerHom p (freeProPMetabelian_hasOpenNormalBasis p sourceData)
    (freeProPAbelian_hasOpenNormalBasis p sourceData),
    freeProPChosenAbelianCoordinates_padicPower,
    freeProPChosenMetabelianGenerator, freeProPChosenAbelianCoordinates_projection_generator,
    Pi.mulSingle_eq_same, toAdd_ofAdd, mul_one]

/-- Abelianization separates all elements of the actual basis inertia subgroup. -/
theorem freeProPGeneratorPowerSubgroup_abelian_injective (i : ULift.{u} (Fin r)) :
    Set.InjOn (freeProPMetabelianAbelianProjection p sourceData hbasis)
      (freeProPGeneratorPowerSubgroup p sourceData hbasis i : Set 𝓜) := by
  rintro x ⟨a, rfl⟩ y ⟨b, rfl⟩ h
  have hab := congrArg
    (fun z : 𝓐 => (freeProPChosenAbelianCoordinates p sourceData hbasis z i).toAdd) h
  have ha := freeProPGeneratorPower_coordinate p sourceData hbasis i a.toAdd
  have hb := freeProPGeneratorPower_coordinate p sourceData hbasis i b.toAdd
  have heq : a.toAdd = b.toAdd := ha.symm.trans (hab.trans hb)
  exact congrArg
    (padicPowerHom p (freeProPMetabelian_hasOpenNormalBasis p sourceData)
      (freeProPChosenMetabelianGenerator p sourceData hbasis i))
    (Multiplicative.ext heq)

/-- The centralizer of the actual basis generator equals its whole p-adic power subgroup. -/
theorem freeProPGeneratorPowerSubgroup_eq_centralizer (i : ULift.{u} (Fin r)) :
    Subgroup.centralizer
      ({freeProPChosenMetabelianGenerator p sourceData hbasis i} : Set 𝓜) =
        freeProPGeneratorPowerSubgroup p sourceData hbasis i := by
  ext g
  constructor
  · intro hg
    obtain ⟨a, ha⟩ := exists_padicPower_eq_of_commute_freeProPMetabelian_generator
      p sourceData hbasis i g (Subgroup.mem_centralizer_singleton_iff.mp hg)
    exact ⟨Multiplicative.ofAdd a, ha.symm⟩
  · rintro ⟨a, rfl⟩
    let f := padicPowerHom p (freeProPMetabelian_hasOpenNormalBasis p sourceData)
      (freeProPChosenMetabelianGenerator p sourceData hbasis i)
    have h := (Commute.all a (Multiplicative.ofAdd (1 : ℤ_[p]))).map f
    have h1 : f (Multiplicative.ofAdd (1 : ℤ_[p])) =
        freeProPChosenMetabelianGenerator p sourceData hbasis i :=
      padicPowerHom_one p (freeProPMetabelian_hasOpenNormalBasis p sourceData) _
    rw [h1] at h
    exact Subgroup.mem_centralizer_singleton_iff.mpr h.eq

/-- Actual basis inertia is self-normalizing in the free pro-p metabelian quotient. -/
theorem freeProPGeneratorPowerSubgroup_self_normalizing (i : ULift.{u} (Fin r)) :
    Subgroup.normalizer (freeProPGeneratorPowerSubgroup p sourceData hbasis i : Set 𝓜) =
      freeProPGeneratorPowerSubgroup p sourceData hbasis i := by
  apply normalizer_eq_of_injective_commutative_quotient _
    (freeProPMetabelianAbelianProjection p sourceData hbasis).toMonoidHom
    (freeProPGeneratorPowerSubgroup_abelian_injective p sourceData hbasis i)
    (freeProPChosenMetabelianGenerator p sourceData hbasis i)
  · exact ⟨Multiplicative.ofAdd (1 : ℤ_[p]),
      padicPowerHom_one p (freeProPMetabelian_hasOpenNormalBasis p sourceData) _⟩
  · exact freeProPGeneratorPowerSubgroup_eq_centralizer p sourceData hbasis i

end CrowellExactSequence
