/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.Profinite.GaloisAction
public import Mathlib.Algebra.MvPolynomial.Rename
public import Mathlib.RingTheory.Localization.FractionRing
public import Mathlib.Topology.Algebra.ClopenNhdofOne

/-!
# Realizing a profinite group as a Galois group

Ribes–Zalesskii, *Profinite Groups*, Theorem 2.11.5. Use one variable
for each element of each finite continuous quotient of the group.
Left translations permute the variables, and both a numerator and a
denominator involve only finitely many of them.
-/

@[expose] public noncomputable section

open MulAction MvPolynomial Filter
open scoped Topology

universe u v

namespace ProCGroups

variable (G : Type u) [Group G]

section Variables

variable (S : Type*) [MulAction G S] (F : Type v) [Field F]

/-- The action permuting indeterminates and fixing the coefficients. -/
@[instance_reducible]
def variableAction : MulSemiringAction G (MvPolynomial S F) where
  smul g := rename (fun s : S ↦ g • s)
  one_smul p := by
    change rename (fun s : S ↦ (1 : G) • s) p = p
    rw [show (fun s : S ↦ (1 : G) • s) = id from funext (one_smul G), rename_id]
    rfl
  mul_smul g h p := by
    change rename (fun s : S ↦ (g * h) • s) p =
      rename (fun s : S ↦ g • s) (rename (fun s : S ↦ h • s) p)
    rw [rename_rename]
    simp only [Function.comp_def, mul_smul]
  smul_zero _ := map_zero _
  smul_add _ := map_add _
  smul_one _ := map_one _
  smul_mul _ := map_mul _

/-- The variables detect the action on the polynomial ring. -/
theorem faithful_variableAction [FaithfulSMul G S] :
    letI := variableAction G S F
    FaithfulSMul G (MvPolynomial S F) := by
  let := variableAction G S F
  refine ⟨fun {g h} he ↦ eq_of_smul_eq_smul fun s : S ↦ ?_⟩
  have hX := he (X s)
  change rename (fun t : S ↦ g • t) (X s : MvPolynomial S F) =
    rename (fun t : S ↦ h • t) (X s) at hX
  rw [rename_X, rename_X] at hX
  exact X_injective hX

variable [TopologicalSpace G] [IsTopologicalGroup G]

/-- A polynomial has open stabilizer when every variable does. -/
theorem isOpen_stabilizer_variableAction (hs : ∀ s : S, IsOpen (stabilizer G s : Set G)) :
    letI := variableAction G S F
    ∀ p : MvPolynomial S F, IsOpen (stabilizer G p : Set G) := by
  let := variableAction G S F
  intro p
  induction p using MvPolynomial.induction_on with
  | C a =>
    apply Subgroup.isOpen_of_mem_nhds (g := (1 : G))
    exact mem_of_superset univ_mem fun g _ ↦ rename_C (fun s : S ↦ g • s) a
  | add p q hp hq =>
    apply Subgroup.isOpen_of_mem_nhds (g := (1 : G))
    refine mem_of_superset (inter_mem (hp.mem_nhds (Subgroup.one_mem _))
      (hq.mem_nhds (Subgroup.one_mem _))) ?_
    rintro g ⟨hg, hg'⟩
    exact (smul_add g p q).trans (congrArg₂ (· + ·) (show g • p = p from hg)
      (show g • q = q from hg'))
  | mul_X p s hp =>
    apply Subgroup.isOpen_of_mem_nhds (g := (1 : G))
    refine mem_of_superset (inter_mem (hp.mem_nhds (Subgroup.one_mem _))
      ((hs s).mem_nhds (Subgroup.one_mem _))) ?_
    rintro g ⟨hg, hg'⟩
    have hx : g • (X s : MvPolynomial S F) = X s :=
      (rename_X (fun t : S ↦ g • t) s).trans (congrArg X (show g • s = s from hg'))
    exact (smul_mul' g p _).trans (congrArg₂ (· * ·) (show g • p = p from hg) hx)

end Variables

variable [TopologicalSpace G] [IsTopologicalGroup G]

/-- Openness of stabilizers passes from an integral domain to its fraction field. -/
theorem isOpen_stabilizer_fractionRing (A K : Type*) [CommRing A] [Field K]
    [MulSemiringAction G A] [Algebra A K] [IsFractionRing A K]
    [MulSemiringAction G K] [SMulDistribClass G A K]
    (hs : ∀ a : A, IsOpen (stabilizer G a : Set G)) (x : K) :
    IsOpen (stabilizer G x : Set G) := by
  obtain ⟨a, b, _, rfl⟩ := IsFractionRing.div_surjective A x
  apply Subgroup.isOpen_of_mem_nhds (g := (1 : G))
  refine mem_of_superset (inter_mem ((hs a).mem_nhds (Subgroup.one_mem _))
    ((hs b).mem_nhds (Subgroup.one_mem _))) ?_
  rintro g ⟨ha, hb⟩
  rw [SetLike.mem_coe, mem_stabilizer_iff, smul_div₀', ← algebraMap.coe_smul',
    ← algebraMap.coe_smul', show g • a = a from ha, show g • b = b from hb]

/-- The disjoint union of all the finite quotients by open normal subgroups. -/
structure QuotientVariable where
  /-- The kernel specifying the quotient. -/
  kernel : OpenNormalSubgroup G
  /-- The index in the finite quotient. -/
  value : G ⧸ (kernel : Subgroup G)

instance : MulAction G (QuotientVariable G) where
  smul g x := ⟨x.kernel, QuotientGroup.mk' (x.kernel : Subgroup G) g * x.value⟩
  one_smul := by
    rintro ⟨U, x⟩
    change (⟨U, QuotientGroup.mk' (U : Subgroup G) 1 * x⟩ : QuotientVariable G) = ⟨U, x⟩
    rw [map_one, one_mul]
  mul_smul := by
    rintro g h ⟨U, x⟩
    let q := QuotientGroup.mk' (U : Subgroup G)
    change (⟨U, q (g * h) * x⟩ : QuotientVariable G) = ⟨U, q g * (q h * x)⟩
    rw [map_mul, mul_assoc]

theorem isOpen_stabilizer_quotientVariable (s : QuotientVariable G) :
    IsOpen (stabilizer G s : Set G) := by
  obtain ⟨U, x⟩ := s
  apply Subgroup.isOpen_of_mem_nhds (g := (1 : G))
  refine mem_of_superset (U.toOpenSubgroup.isOpen.mem_nhds (U.one_mem)) ?_
  intro g hg
  change (⟨U, QuotientGroup.mk' (U : Subgroup G) g * x⟩ : QuotientVariable G) = ⟨U, x⟩
  rw [show QuotientGroup.mk' (U : Subgroup G) g = 1 from (QuotientGroup.eq_one_iff g).mpr hg,
    one_mul]

variable [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G]

instance : FaithfulSMul G (QuotientVariable G) where
  eq_of_smul_eq_smul := by
    intro g h he
    by_contra hne
    obtain ⟨U, hU⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one
      (isClosed_singleton (x := g⁻¹ * h)).isOpen_compl
      (show (1 : G) ∈ ({g⁻¹ * h} : Set G)ᶜ from fun h₁ ↦ hne (inv_mul_eq_one.mp h₁.symm))
    have e := he (⟨U, 1⟩ : QuotientVariable G)
    change (⟨U, QuotientGroup.mk' (U : Subgroup G) g * 1⟩ : QuotientVariable G) =
      ⟨U, QuotientGroup.mk' (U : Subgroup G) h * 1⟩ at e
    rw [mul_one, mul_one] at e
    have eq : QuotientGroup.mk' (U : Subgroup G) g = QuotientGroup.mk' (U : Subgroup G) h :=
      eq_of_heq (QuotientVariable.mk.inj e).2
    exact hU ((QuotientGroup.eq (s := (U : Subgroup G))).mp eq) rfl

/-- Over any field of coefficients, a profinite group occurs as the Galois
group of a rational function field over a suitable subfield. -/
theorem exists_galois_subfield (F : Type v) [Field F] :
    let K := FractionRing (MvPolynomial (QuotientVariable G) F)
    ∃ L : Subfield K, IsGalois L K ∧ Nonempty (G ≃ₜ* Gal(K/L)) := by
  let S := QuotientVariable G
  let A := MvPolynomial S F
  let K := FractionRing A
  let := variableAction G S F
  have : FaithfulSMul G A := faithful_variableAction G S F
  let := IsFractionRing.mulSemiringAction G A K
  have : FaithfulSMul G K := IsFractionRing.faithfulSMul G A K
  have h := isOpen_stabilizer_fractionRing G A K
    (isOpen_stabilizer_variableAction G S F (isOpen_stabilizer_quotientVariable G))
  exact ⟨FixedPoints.subfield G K, isGalois_fixedField_of_open_stabilizers G K h,
    ⟨galoisEquivOfOpenStabilizers G K h⟩⟩

/-- **Ribes–Zalesskii, Theorem 2.11.5.** Every profinite group is the
Galois group of a Galois extension of fields, with its Krull topology. -/
theorem exists_galois_extension :
    ∃ (K : Type u) (_ : Field K) (L : Subfield K),
      IsGalois L K ∧ Nonempty (G ≃ₜ* Gal(K/L)) :=
  ⟨FractionRing (MvPolynomial (QuotientVariable G) ℚ), inferInstance, exists_galois_subfield G ℚ⟩

end ProCGroups
