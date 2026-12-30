/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.GaloisCohomology.Dimension.TopDegree.Nonvanishing

/-!
# Nonvanishing detected on a retract

For trivial prime-field coefficients a continuous group retraction
induces a split injection on cohomology in every degree.
-/

@[expose] public section

namespace ContinuousCohomology

open CategoryTheory TopRep ContRepresentation AddCommGroup
open ProCGroups ProCGroups.ProC ClassFieldTower.Cohomology

universe u

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {H : Type u} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]

/-- Restriction along a continuous homomorphism with trivial integral
coefficients of order p. -/
noncomputable def trivialPrimeRestriction (p : ℕ) (r : G →ₜ* H) (n : ℕ) :
    continuousCohomology n (trivialIntegralZModPLifted p H) ⟶
      continuousCohomology n (trivialIntegralZModPLifted p G) :=
  map (X := trivialIntegralZModPLifted p H) r (𝟙 (trivialIntegralZModPLifted p G)) n

/-- Restriction along the section splits pullback along a retraction. -/
theorem trivialPrimeRestriction_retract (p : ℕ) (r : G →ₜ* H) (s : H →ₜ* G)
    (hrs : r.comp s = ContinuousMonoidHom.id H) (n : ℕ) :
    Function.LeftInverse (trivialPrimeRestriction p s n) (trivialPrimeRestriction p r n) := by
  have he : trivialPrimeRestriction p r n ≫ trivialPrimeRestriction p s n =
      𝟙 (continuousCohomology n (trivialIntegralZModPLifted p H)) := by
    calc
      _ = trivialPrimeRestriction p (r.comp s) n :=
        (map_comp (X := trivialIntegralZModPLifted p H) (Y := trivialIntegralZModPLifted p G)
          (Z := trivialIntegralZModPLifted p H) r s (𝟙 _) (𝟙 _) n).symm
      _ = _ := by rw [hrs]; exact map_id _ _
  exact fun x ↦ ConcreteCategory.congr_hom he x

/-- A pro-p retract of dimension n forces nonzero degree n
cohomology of the ambient group with trivial prime-field coefficients. -/
theorem nontrivial_top_trivial_of_retract [CompactSpace H] {p : ℕ} [Fact p.Prime]
    (r : G →ₜ* H) (s : H →ₜ* G) (hrs : r.comp s = ContinuousMonoidHom.id H)
    (hH : HasPGroupOpenNormalBasis p H) {n : ℕ} (hd : dimension H = n) :
    Nontrivial (continuousCohomology n (trivialIntegralZModPLifted p G)) := by
  have := nontrivial_top_trivial_of_proP hH hd
  exact (trivialPrimeRestriction_retract p r s hrs n).injective.nontrivial

end ContinuousCohomology
