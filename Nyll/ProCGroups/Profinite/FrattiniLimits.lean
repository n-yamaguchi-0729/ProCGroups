/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.Profinite.FrattiniGeneration

/-!
# Frattini subgroups in inverse limits

The inverse-limit assertion is expressed inside the ambient limit:
the coherent families of Frattini elements form precisely its Frattini
subgroup. Finite quotients also give a basis with nilpotent quotients
for the Frattini subgroup itself.
-/

@[expose] public section

open ClassFieldTower.ProP

namespace ProCGroups.Frattini

open InverseSystems Generation ProC ProC.OpenNormalSubgroup

/-- **Ribes–Zalesskii, Proposition 2.8.2(c).** Frattini membership in a
surjective inverse system of profinite groups is tested componentwise. -/
theorem mem_inverseLimit_iff {I : Type*} [Preorder I] [Nonempty I]
    (S : InverseSystem (I := I)) [∀ i, Group (S.X i)] [IsGroupSystem S]
    [∀ i, IsTopologicalGroup (S.X i)] [∀ i, CompactSpace (S.X i)]
    [∀ i, T2Space (S.X i)] [∀ i, TotallyDisconnectedSpace (S.X i)]
    (hdir : Directed (· ≤ ·) (id : I → I))
    (hsurj : ∀ {i j : I} (hij : i ≤ j), Function.Surjective (S.map hij))
    {x : S.inverseLimit} :
    x ∈ profiniteFrattini S.inverseLimit ↔ ∀ i, S.projection i x ∈ profiniteFrattini (S.X i) := by
  constructor
  · intro hx i
    let p : S.inverseLimit →ₜ* S.X i := ⟨projectionHom S i, S.continuous_projection i⟩
    exact map_le_of_surjective p (S.surjective_π hdir hsurj i) ⟨x, hx, rfl⟩
  · intro hx
    apply mem_iff_nongenerator.mpr
    intro X hX
    rw [topologicallyGenerates_iff_forall_projection_inverseLimit hdir hsurj] at hX ⊢
    intro i
    apply mem_iff_nongenerator.mp (hx i)
    rw [← Set.image_insert_eq]
    exact hX i

/-- **Ribes–Zalesskii, Corollary 2.8.4.** The Frattini subgroup of a
profinite group is pronilpotent. -/
theorem pronilpotent (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [TotallyDisconnectedSpace G] :
    HasOpenNormalBasisInClass FiniteGroupClass.nilpotent (profiniteFrattini G) := by
  let P := profiniteFrattini G
  intro W hopen h1
  obtain ⟨O, ho, rfl⟩ := isOpen_induced_iff.mp hopen
  obtain ⟨U, hu⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one
    ho (show (1 : G) ∈ O from h1)
  let Q := G ⧸ (U : Subgroup G)
  let φ := (quotientProj U).toMonoidHom.comp P.subtype
  let f : P →ₜ* frattini Q :=
    ⟨φ.codRestrict (frattini Q) (fun x ↦ mem_profiniteFrattini_iff.mp x.property U),
      ((quotientProj U).continuous.comp continuous_subtypeVal).subtype_mk _⟩
  refine ⟨OpenNormalSubgroup.ker f, ?_, ?_⟩
  · intro x hx
    have he : quotientProj U (x : G) = 1 :=
      congrArg Subtype.val (show f x = 1 from hx)
    exact hu (quotientProj_eq_one_iff.mp he)
  · have : Group.IsNilpotent (frattini Q) := frattini_nilpotent
    let e := QuotientGroup.quotientKerEquivRange f.toMonoidHom
    exact ⟨Finite.of_injective e e.injective, Group.nilpotent_of_mulEquiv e.symm⟩

end ProCGroups.Frattini
