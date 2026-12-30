/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.Abelian.ContinuousCharacterExtension
public import Nyll.ProCGroups.Abelian.RationalCharacters

/-!
# Character values detected by finite quotients

On a profinite abelian group, the possible values of a character at a point are
determined by the orders of its images in finite quotients. For a procyclic group
this describes the whole character group by evaluation at a generator.
-/

@[expose] public section

noncomputable section

namespace ProCGroups.Duality

variable {G : Type*} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [TotallyDisconnectedSpace G]

/-- Evaluate a continuous character in the rational circle. -/
def rationalEvaluation (g : G) : PontryaginDual G →* RationalCircle :=
  MonoidHom.mk' (fun χ ↦ profiniteRationalEquiv.symm χ g) (by
    intro χ ψ
    rw [map_mul]
    rfl)

/-- Inclusion into the real circle gives ordinary evaluation. -/
theorem rationalInclusion_evaluation (g : G) (χ : PontryaginDual G) :
    rationalInclusion (rationalEvaluation g χ) = χ g :=
  congrArg (fun η : PontryaginDual G ↦ η g) (profiniteRationalEquiv.apply_symm_apply χ)

/-- A character on a procyclic group is determined by its value at a generator. -/
theorem rationalEvaluation_injective {g : G} (hg : DenseRange fun n : ℤ ↦ g ^ n) :
    Function.Injective (rationalEvaluation g) := by
  intro χ ψ h
  have he : χ g = ψ g := by
    rw [← rationalInclusion_evaluation g χ, h, rationalInclusion_evaluation]
  exact DFunLike.coe_injective (hg.equalizer χ.continuous ψ.continuous (by
    funext n
    exact (map_zpow χ g n).trans ((congrArg (· ^ n) he).trans (map_zpow ψ g n).symm)))

/-- A prescribed rational value occurs at a point exactly when its order divides
the order of the point modulo some open subgroup. -/
theorem mem_range_rationalEvaluation_iff (g : G) (x : RationalCircle) :
    x ∈ (rationalEvaluation g).range ↔
      ∃ V : OpenSubgroup G, orderOf x ∣ orderOf (QuotientGroup.mk' V.toSubgroup g) := by
  constructor
  · rintro ⟨χ, rfl⟩
    have : NonarchimedeanGroup G := nonarchimedean_of_profinite
    let V : OpenSubgroup G := ⟨χ.toMonoidHom.ker, isOpen_ker_character χ⟩
    refine ⟨V, orderOf_dvd_iff_pow_eq_one.mpr ?_⟩
    let q := QuotientGroup.mk' V.toSubgroup
    have h : g ^ orderOf (q g) ∈ V.toSubgroup := by
      apply (QuotientGroup.eq_one_iff _).mp
      change q (g ^ orderOf (q g)) = 1
      rw [map_pow, pow_orderOf_eq_one]
    apply rationalInclusion_injective
    rw [map_pow, rationalInclusion_evaluation, map_one, ← map_pow]
    exact h
  · rintro ⟨V, hx⟩
    have := QuotientGroup.discreteTopology V.isOpen'
    let Q := G ⧸ V.toSubgroup
    let q : G →ₜ* Q := ⟨QuotientGroup.mk' V.toSubgroup, continuous_quotient_mk'⟩
    let f := zpowersHom Q (q g)
    let t := zpowersHom Circle (rationalInclusion x)
    have hk : f.ker ≤ t.ker := by
      intro a ha
      have h : (orderOf (q g) : ℤ) ∣ a.toAdd := orderOf_dvd_iff_zpow_eq_one.mpr ha
      have hx' : (orderOf x : ℤ) ∣ a.toAdd := dvd_trans (Int.natCast_dvd_natCast.mpr hx) h
      change rationalInclusion x ^ a.toAdd = 1
      rw [← map_zpow, orderOf_dvd_iff_zpow_eq_one.mp hx', map_one]
    obtain ⟨ψ, hψ⟩ := exists_abstract_character_lift f t hk
    let η : PontryaginDual Q := ⟨ψ, continuous_of_discreteTopology⟩
    refine ⟨PontryaginDual.map q η, rationalInclusion_injective ?_⟩
    rw [rationalInclusion_evaluation, PontryaginDual.map_apply]
    have he := DFunLike.congr_fun hψ (Multiplicative.ofAdd 1)
    change ψ (q g ^ (1 : ℤ)) = rationalInclusion x ^ (1 : ℤ) at he
    rw [zpow_one, zpow_one] at he
    exact he

end ProCGroups.Duality
