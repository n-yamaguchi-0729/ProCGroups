/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.FiniteGroups.Classes

/-!
# Subdirect products through successive extensions

For finite group classes closed under normal subgroups and extensions,
a separating family of epimorphisms to members of the class detects
membership. This gives the formation property for the classes specified
by composition factors in Ribes–Zalesskii, §2.1.
-/

@[expose] public section

namespace ProCGroups.FiniteGroupClass

universe u v

variable {C : FiniteGroupClass.{u}}

/-- For a surjective homomorphism, membership of the kernel and target
is enough in an extension-closed class. -/
theorem ExtensionClosed.of_ker (hE : ExtensionClosed C) {G H : Type u}
    [Group G] [Group H] {f : G →* H} (hf : Function.Surjective f)
    (hk : C f.ker) (hH : C H) : C G :=
  hE f.ker hk (C.mem_of_mulEquiv (QuotientGroup.quotientKerEquivOfSurjective f hf).symm hH)

/-- Induct on the finite family by first taking the kernel of one map,
then restricting the other maps to this kernel. The resulting images
are normal subgroups of the original targets. -/
theorem mem_of_separating_family (h₁ : ContainsTrivialQuotients C)
    (hN : NormalSubgroupClosed C) (hE : ExtensionClosed C)
    {ι : Type v} (s : Finset ι) {G : Type u} [Group G]
    {H : ι → Type u} [∀ i, Group (H i)] (f : ∀ i, G →* H i)
    (hf : ∀ i ∈ s, Function.Surjective (f i))
    (hker : ∀ x, (∀ i ∈ s, f i x = 1) → x = 1) (hH : ∀ i ∈ s, C (H i)) : C G := by
  classical
  induction s using Finset.induction_on generalizing G H with
  | empty =>
    have h (x : G) : x = 1 := hker x fun i hi ↦ (Finset.notMem_empty i hi).elim
    exact h₁.of_subsingleton ⟨fun x y ↦ (h x).trans (h y).symm⟩
  | @insert i s _ ih =>
    let K := (f i).ker
    have hi := Finset.mem_insert_self i s
    refine hE.of_ker (hf i hi) ?_ (hH i hi)
    refine ih (fun j ↦ (f j).subgroupMap K)
      (fun j _ ↦ (f j).subgroupMap_surjective K) ?_ ?_
    · intro x hx
      apply Subtype.ext
      apply hker x.val
      intro j hj
      rcases Finset.mem_insert.mp hj with rfl | hj
      · exact x.property
      · exact congrArg Subtype.val (hx j hj)
    · intro j hj
      have hj' : j ∈ insert i s := Finset.mem_insert.mpr (.inr hj)
      have : (K.map (f j)).Normal := (inferInstance : K.Normal).map _ (hf j hj')
      exact hN _ (hH j hj')

/-- Normal subgroup and extension closure imply closure under all finite
subdirect products when the trivial group belongs to the class. -/
theorem finiteSubdirectProductClosed_of_normal_extension (h₁ : ContainsTrivialQuotients C)
    (hN : NormalSubgroupClosed C) (hE : ExtensionClosed C) :
    FiniteSubdirectProductClosed C := by
  intro ι _ G _ H _ f hi hs hH
  refine mem_of_separating_family h₁ hN hE Finset.univ
    (fun i ↦ (Pi.evalMonoidHom H i).comp f) (fun i _ ↦ hs i) ?_ (fun i _ ↦ hH i)
  intro x hx
  apply hi
  rw [map_one]
  exact funext fun i ↦ hx i (Finset.mem_univ i)

/-- To construct a Melnikov formation, it suffices to verify the three
closure properties and membership of a trivial group. -/
theorem melnikovFormation_of_closure (h₁ : ContainsTrivialQuotients C)
    (hN : NormalSubgroupClosed C) (hQ : QuotientClosed C) (hE : ExtensionClosed C) :
    MelnikovFormation C :=
  ⟨⟨hQ, finiteSubdirectProductClosed_of_normal_extension h₁ hN hE⟩, hN, hE⟩

end ProCGroups.FiniteGroupClass
