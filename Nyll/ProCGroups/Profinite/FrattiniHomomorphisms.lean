/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.Profinite.Frattini

/-!
# The Frattini quotient functor on pro-p groups

The closed power–commutator formula makes the Frattini subgroup
functorial even along homomorphisms which are not surjective. For
epimorphisms, compactness of the source gives equality of the images.
-/

@[expose] public section

namespace ProCGroups.Frattini

open ClassFieldTower.ProP ProC
open scoped IsMulCommutative

variable {p : ℕ} [Fact p.Prime] {G H : Type*} [Group G] [Group H]
  [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
  [TotallyDisconnectedSpace G]
  [TopologicalSpace H] [IsTopologicalGroup H] [CompactSpace H] [T2Space H]
  [TotallyDisconnectedSpace H]

/-- **Ribes–Zalesskii, Lemma 2.8.7(b).** The Frattini quotient of a
pro-`p` group is elementary abelian. -/
theorem quotient_elementary_abelian (hG : HasPGroupOpenNormalBasis p G) :
    IsMulCommutative (G ⧸ profiniteFrattini G) ∧
      ∀ x : G ⧸ profiniteFrattini G, x ^ p = 1 := by
  constructor
  · exact Subgroup.Normal.quotient_commutative_iff_commutator_le.mpr
      ((commutator_le_closedPowerCommutator p G).trans
        (closedPowerCommutator_le_profiniteFrattini hG))
  · intro x
    obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective (profiniteFrattini G) x
    rw [← map_pow, QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff]
    exact closedPowerCommutator_le_profiniteFrattini hG (pow_mem_closedPowerCommutator p G g)

/-- The vector space structure over the prime field on the additive
Frattini quotient, with addition induced by the given group law. -/
noncomputable abbrev quotientModule (hG : HasPGroupOpenNormalBasis p G) :
    letI : IsMulCommutative (G ⧸ profiniteFrattini G) := (quotient_elementary_abelian hG).1
    Module (ZMod p) (Additive (G ⧸ profiniteFrattini G)) := by
  letI : IsMulCommutative (G ⧸ profiniteFrattini G) := (quotient_elementary_abelian hG).1
  exact AddCommGroup.zmodModule fun x : Additive (G ⧸ profiniteFrattini G) ↦
    (quotient_elementary_abelian hG).2 x.toMul

/-- **Ribes–Zalesskii, Corollary 2.8.8(a).** Arbitrary continuous
homomorphisms between pro-`p` groups respect the Frattini subgroups. -/
theorem map_le_of_pro_p (hG : HasPGroupOpenNormalBasis p G) (hH : HasPGroupOpenNormalBasis p H)
    (f : G →ₜ* H) :
    (profiniteFrattini G).map f.toMonoidHom ≤ profiniteFrattini H := by
  rw [profiniteFrattini_eq_closedPowerCommutator hG, profiniteFrattini_eq_closedPowerCommutator hH]
  exact closedPowerCommutator_map_le p G f

/-- **Ribes–Zalesskii, Corollary 2.8.8(b).** Epimorphisms between
pro-`p` groups take the Frattini subgroup onto the Frattini subgroup. -/
theorem map_eq_of_pro_p (hG : HasPGroupOpenNormalBasis p G) (hH : HasPGroupOpenNormalBasis p H)
    (f : G →ₜ* H) (hf : Function.Surjective f) :
    (profiniteFrattini G).map f.toMonoidHom = profiniteFrattini H := by
  refine le_antisymm (map_le_of_pro_p hG hH f) ?_
  rw [profiniteFrattini_eq_closedPowerCommutator hH]
  apply Subgroup.topologicalClosure_minimal
  · refine sup_le ((powerSubgroup_le_map_of_surjective f.toMonoidHom hf).trans ?_)
      ((commutator_le_map_of_surjective f.toMonoidHom hf).trans ?_)
    · exact Subgroup.map_mono ((powerSubgroup_le_closedPowerCommutator p G).trans
        (closedPowerCommutator_le_profiniteFrattini hG))
    · exact Subgroup.map_mono ((commutator_le_closedPowerCommutator p G).trans
        (closedPowerCommutator_le_profiniteFrattini hG))
  · exact (isClosed_profiniteFrattini.isCompact.image f.continuous).isClosed

/-- The continuous homomorphism of Frattini quotients induced by a
continuous homomorphism of pro-`p` groups. -/
def quotientMap (hG : HasPGroupOpenNormalBasis p G) (hH : HasPGroupOpenNormalBasis p H)
    (f : G →ₜ* H) : G ⧸ profiniteFrattini G →ₜ* H ⧸ profiniteFrattini H :=
  ⟨QuotientGroup.map _ _ f.toMonoidHom (Subgroup.map_le_iff_le_comap.mp (map_le_of_pro_p hG hH f)),
    (QuotientGroup.isQuotientMap_mk _).continuous_iff.mpr
      (QuotientGroup.continuous_mk.comp f.continuous)⟩

/-- The quotient square commutes on representatives. -/
theorem quotientMap_mk (hG : HasPGroupOpenNormalBasis p G) (hH : HasPGroupOpenNormalBasis p H)
    (f : G →ₜ* H) (g : G) :
    quotientMap hG hH f g = (f g : H ⧸ profiniteFrattini H) := rfl

/-- The induced homomorphism on Frattini quotients preserves surjectivity. -/
theorem quotientMap_surjective (hG : HasPGroupOpenNormalBasis p G)
    (hH : HasPGroupOpenNormalBasis p H) (f : G →ₜ* H) (hf : Function.Surjective f) :
    Function.Surjective (quotientMap hG hH f) := by
  intro y
  obtain ⟨h, rfl⟩ := QuotientGroup.mk'_surjective (profiniteFrattini H) y
  obtain ⟨g, rfl⟩ := hf h
  exact ⟨g, rfl⟩

end ProCGroups.Frattini
