/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.Abelian.DualExactness

/-!
# Powers, torsion and divisibility under Pontryagin duality

The adjoint of a power homomorphism is the corresponding power map
on the dual. Exactness thus exchanges torsion with divisibility.
The discrete case does not require a torsion assumption.
-/

@[expose] public section

noncomputable section

namespace ProCGroups.Duality

variable {G : Type*} [CommGroup G] [TopologicalSpace G]

/-- **Ribes–Zalesskii, Lemma 2.9.11(a).** The annihilator of the subgroup of
`n`th powers is precisely the `n`-torsion subgroup of the dual. -/
theorem annihilator_powers (G : Type*) [CommGroup G] [TopologicalSpace G] (n : ℕ) :
    annihilator (powMonoidHom (α := G) n).range =
      (powMonoidHom (α := PontryaginDual G) n).ker := by
  ext χ
  change χ ∈ annihilator _ ↔ χ ^ n = 1
  have he (x : G) : (χ ^ n) x = χ (x ^ n) :=
    (pow_apply (F := G →ₜ* Circle) χ n x).trans (map_pow χ _ _).symm
  constructor
  · exact fun h ↦ PontryaginDual.ext fun x ↦ (he x).trans (h _ ⟨x, rfl⟩)
  · intro h
    rintro _ ⟨x, rfl⟩
    exact (he x).symm.trans (congrArg (fun ψ : PontryaginDual G ↦ ψ x) h)

variable [IsTopologicalGroup G] [T2Space G] [TotallyDisconnectedSpace G]

omit [T2Space G] in
private theorem nonarchimedean_of_discrete_or_compact (h : DiscreteTopology G ∨ CompactSpace G) :
    NonarchimedeanGroup G := by
  rcases h with hd | hc
  · exact nonarchimedean_of_discrete
  · exact nonarchimedean_of_profinite

omit [IsTopologicalGroup G] [TotallyDisconnectedSpace G] in
private theorem isClosedMap_of_discrete_or_compact (h : DiscreteTopology G ∨ CompactSpace G)
    (f : G →ₜ* G) : IsClosedMap f := by
  rcases h with hd | hc
  · exact fun _ _ ↦ isClosed_discrete _
  · exact f.continuous.isClosedMap

private def powerMap (G : Type*) [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G]
    (n : ℕ) : G →ₜ* G := ⟨powMonoidHom n, continuous_pow n⟩

omit [T2Space G] [TotallyDisconnectedSpace G] in
private theorem map_powerMap (n : ℕ) (χ : PontryaginDual G) :
    PontryaginDual.map (powerMap G n) χ = χ ^ n :=
  PontryaginDual.ext fun x ↦
    (map_pow χ x n).trans (pow_apply (F := G →ₜ* Circle) χ n x).symm

/-- **Ribes–Zalesskii, Lemma 2.9.11(b).** The annihilator of `n`-torsion is the
subgroup of all `n`th powers in the dual. -/
theorem annihilator_torsion (h : DiscreteTopology G ∨ CompactSpace G) (n : ℕ) :
    annihilator (powMonoidHom (α := G) n).ker =
      (powMonoidHom (α := PontryaginDual G) n).range := by
  have := nonarchimedean_of_discrete_or_compact h
  have he : (PontryaginDual.map (powerMap G n)).toMonoidHom = powMonoidHom n :=
    MonoidHom.ext (map_powerMap n)
  rw [← he, range_map _ (isClosedMap_of_discrete_or_compact h _)]
  rfl

omit [IsTopologicalGroup G] [T2Space G] [TotallyDisconnectedSpace G] in
private theorem torsionFree_iff_injective (A : Type*) [CommGroup A] :
    IsMulTorsionFree A ↔ ∀ n : ℕ, n ≠ 0 → Function.Injective (fun x : A ↦ x ^ n) := by
  constructor
  · intro ht n hn
    exact fun _ _ h ↦ (Commute.all _ _).eq_of_pow_eq_pow hn h
  · exact fun h ↦ (isMulTorsionFree_iff _).mpr fun {n} hn {_ _} _ he ↦ h n hn he

/-- **Ribes–Zalesskii, Theorem 2.9.12.** A discrete or profinite abelian
group is divisible if and only if its character group is torsion-free. -/
theorem divisible_iff_dual_torsionFree (h : DiscreteTopology G ∨ CompactSpace G) :
    IsRootableBy G ℕ ↔ IsMulTorsionFree (PontryaginDual G) := by
  have := nonarchimedean_of_discrete_or_compact h
  rw [isRootableBy_iff_pow_surjective, torsionFree_iff_injective]
  refine forall_congr' fun n ↦ forall_congr' fun _ ↦ ?_
  have he := (injective_map_iff (powerMap G n) (isClosedMap_of_discrete_or_compact h _)).symm
  rw [show ⇑(PontryaginDual.map (powerMap G n)) = fun χ ↦ χ ^ n from funext (map_powerMap n)] at he
  exact he

/-- The converse duality between torsion-freeness and divisibility,
also valid for discrete groups with elements of infinite order. -/
theorem torsionFree_iff_dual_divisible (h : DiscreteTopology G ∨ CompactSpace G) :
    IsMulTorsionFree G ↔ IsRootableBy (PontryaginDual G) ℕ := by
  have := nonarchimedean_of_discrete_or_compact h
  rw [isRootableBy_iff_pow_surjective, torsionFree_iff_injective]
  refine forall_congr' fun n ↦ forall_congr' fun _ ↦ ?_
  have he := (surjective_map_iff (powerMap G n) (isClosedMap_of_discrete_or_compact h _)).symm
  rw [show ⇑(PontryaginDual.map (powerMap G n)) = fun χ ↦ χ ^ n from funext (map_powerMap n)] at he
  exact he

end ProCGroups.Duality
