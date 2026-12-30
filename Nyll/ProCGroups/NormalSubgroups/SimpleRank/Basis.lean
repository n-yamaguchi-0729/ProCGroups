/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.NormalSubgroups.SimpleRank.Kernels
public import Nyll.ProCGroups.NormalSubgroups.SimpleProducts.FactorCount

/-!
# Simple ranks

Choose a maximal independent family among the quotient kernels with
target S. For finite simple S this realizes the quotient by the
S-residual as a power of S. The number of factors is independent of the
choice of this family.
-/

@[expose] public section

namespace ProCGroups.NormalSubgroups

open scoped Cardinal

universe u v w

variable (S : Type v) (G : Type u) [Group S] [Group G] [TopologicalSpace S] [TopologicalSpace G]
  [CompactSpace G] [T1Space S]

/-- Maximal independent families of S-quotient kernels exist. -/
theorem exists_simpleBasis :
    ∃ t : Set (simpleKernels S G), Maximal (IndependentQuotients simpleProjection) t := by
  obtain ⟨t, _, ht⟩ := (independentQuotients_empty
    (f := simpleProjection (S := S) (G := G))).exists_maximal
  exact ⟨t, ht⟩

/-- A maximal independent family of S-quotient kernels. -/
noncomputable def simpleBasis : Set (simpleKernels S G) :=
  Classical.choose (exists_simpleBasis S G)

/-- The chosen family is independent and maximal. -/
theorem simpleBasis_maximal :
    Maximal (IndependentQuotients simpleProjection) (simpleBasis S G) :=
  Classical.choose_spec (exists_simpleBasis S G)

/-- **Ribes–Zalesskii, §8.2.** The S-rank r_S(G). For finite simple S
this counts the factors in G/M_S(G). -/
noncomputable def simpleRank : Cardinal.{u} :=
  #(simpleBasis S G)

/-- The map to the power indexed by the chosen basis. -/
noncomputable def simplePowerProjection : G →ₜ* (simpleBasis S G → S) :=
  partialJointHom simpleProjection (simpleBasis S G)

/-- The power of S indexed by the basis is a quotient of G. -/
theorem simplePowerProjection_surjective :
    Function.Surjective (simplePowerProjection S G) :=
  (simpleBasis_maximal S G).1.surjective

variable [IsSimpleGroup S]

/-- When S is simple, the kernel of the projection is the S-residual. -/
theorem ker_simplePowerProjection :
    (simplePowerProjection S G).toMonoidHom.ker = simpleResidual S G :=
  (ker_eq_of_maximal (fun i _ _ ↦ simpleProjection_surjective i)
    (simpleBasis_maximal S G)).trans ker_joint_simpleProjection

/-- The quotient by the S-residual as an explicit power of S. -/
noncomputable def simpleResidualQuotientEquiv [T2Space S] :
    (G ⧸ simpleResidual S G) ≃ₜ* (simpleBasis S G → S) :=
  ContinuousMonoidHom.quotientContinuousMulEquivOfSurjective (simplePowerProjection S G)
    (simplePowerProjection_surjective S G) (ker_simplePowerProjection S G)

variable {S G} [Finite S] [DiscreteTopology S]

/-- The defining number of factors does not depend on the chosen
isomorphism, even when the index sets belong to different universes. -/
theorem simpleBasis_equiv_of_quotient_equiv {I : Type w}
    (e : (G ⧸ simpleResidual S G) ≃ₜ* (I → S)) : Nonempty (simpleBasis S G ≃ I) :=
  SimpleProduct.index_equiv ((simpleResidualQuotientEquiv S G).symm.trans e)

/-- A product description of G/M_S(G) computes the S-rank. -/
theorem simpleRank_eq_of_quotient_equiv {I : Type u}
    (e : (G ⧸ simpleResidual S G) ≃ₜ* (I → S)) : simpleRank S G = #I :=
  Cardinal.eq.mpr (simpleBasis_equiv_of_quotient_equiv e)

/-- For nonabelian simple S, the rank counts all S-quotient kernels. -/
theorem simpleRank_eq_mk_simpleKernels [IsTopologicalGroup G] (hn : IsNoncommutativeGroup S) :
    simpleRank S G = #(simpleKernels S G) := by
  have hi : Function.Injective fun i : simpleKernels S G ↦
      (simpleProjection i).toMonoidHom.ker := by
    intro i j he
    change (simpleProjection i).toMonoidHom.ker = (simpleProjection j).toMonoidHom.ker at he
    rw [ker_simpleProjection, ker_simpleProjection] at he
    exact Subtype.ext he
  have hs := surjective_jointHom_of_noncommutative simpleProjection_surjective (fun _ ↦ hn) hi
  exact simpleRank_eq_of_quotient_equiv
    (ContinuousMonoidHom.quotientContinuousMulEquivOfSurjective _ hs ker_joint_simpleProjection)

end ProCGroups.NormalSubgroups
