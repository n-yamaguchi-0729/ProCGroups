/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Topology.Algebra.OpenSubgroup
public import Mathlib.Topology.Algebra.Group.Quotient
public import Mathlib.Algebra.Group.Subgroup.ZPowers.Basic
public import Mathlib.Topology.Instances.Int
public import Mathlib.GroupTheory.QuotientGroup.Basic

/-! # Restriction of the open subgroup correspondence to degree zero -/

@[expose] public section

namespace ProCGroups.Abelian

variable {A B : Type*} [AddCommGroup A] [AddCommGroup B] [TopologicalSpace B]
    [IsTopologicalAddGroup B] (ρ : A →+ B) (H : AddSubgroup A)

/-- The open subgroup associated with a discrete quotient must pull
back to its exact kernel, without any closure on the source. -/
def Corresponds : Prop :=
  (∃! V : OpenAddSubgroup B, V.toAddSubgroup.comap ρ = H) ∧ Finite (A ⧸ H)

theorem corresponds_of_dense [CompactSpace B] (hd : DenseRange ρ)
    (h : ∃ V : OpenAddSubgroup B, V.toAddSubgroup.comap ρ = H) : Corresponds ρ H := by
  obtain ⟨V, rfl⟩ := h
  have hf : Finite (B ⧸ V.toAddSubgroup) := inferInstance
  have he : V.toAddSubgroup.comap ρ =
      ((QuotientAddGroup.mk' V.toAddSubgroup).comp ρ).ker := by
    ext x
    exact (QuotientAddGroup.eq_zero_iff (N := V.toAddSubgroup) (ρ x)).symm
  refine ⟨⟨V, rfl, ?_⟩, ?_⟩
  · intro U hu
    ext b
    apply hd.induction_on (p := fun y ↦ y ∈ U ↔ y ∈ V) b
    · simpa only [iff_def] using! (isClosed_imp U.isOpen V.isClosed).inter
        (isClosed_imp V.isOpen U.isClosed)
    · intro a
      change a ∈ U.toAddSubgroup.comap ρ ↔ a ∈ V.toAddSubgroup.comap ρ
      rw [hu]
  · rw [he]
    exact Finite.of_injective _ (QuotientAddGroup.kerLift_injective _)

theorem corresponds_of_extension [CompactSpace B] (hd : DenseRange ρ)
    [TopologicalSpace (A ⧸ H)] [DiscreteTopology (A ⧸ H)]
    (ψ : B →+ (A ⧸ H)) (hc : Continuous ψ) (he : ψ.comp ρ = QuotientAddGroup.mk' H) :
    Corresponds ρ H := by
  let V : OpenAddSubgroup B := ⟨ψ.ker, (isOpen_discrete {0}).preimage hc⟩
  apply corresponds_of_dense ρ H hd
  refine ⟨V, ?_⟩
  ext x
  change ψ.comp ρ x = 0 ↔ x ∈ H
  rw [he]
  exact QuotientAddGroup.eq_zero_iff x

variable [TopologicalSpace A] [IsTopologicalAddGroup A] (d : A →+ ℤ)

/-- Adjoin the multiples of any element of positive degree to an open
subgroup of the degree-zero part. Its intersection with degree zero is
the original subgroup, even if the degree is not onto. -/
theorem exists_open_of_degree_zero (hc : Continuous d) {t : A} (ht : 0 < d t)
    (K : OpenAddSubgroup d.ker) :
    ∃ U : OpenAddSubgroup A, U.toAddSubgroup.map d ≠ ⊥ ∧
      U.toAddSubgroup.comap d.ker.subtype = K.toAddSubgroup := by
  let L := K.toAddSubgroup.map d.ker.subtype
  have ho : IsOpen (d.ker : Set A) := (isOpen_discrete {0}).preimage hc
  have hL : IsOpen (L : Set A) := ho.isOpenMap_subtypeVal _ K.isOpen
  let U := L ⊔ AddSubgroup.zmultiples t
  have htU : t ∈ U := AddSubgroup.mem_sup_right (AddSubgroup.mem_zmultiples t)
  refine ⟨⟨U, AddSubgroup.isOpen_mono le_sup_left hL⟩, ?_, ?_⟩
  · intro h
    have hx : d t ∈ U.map d := ⟨_, htU, rfl⟩
    exact ht.ne' (show d t ∈ (⊥ : AddSubgroup ℤ) from h ▸ hx)
  · ext x
    change x.val ∈ U ↔ x ∈ K
    refine ⟨fun hx ↦ ?_, fun hx ↦ AddSubgroup.mem_sup_left ⟨x, hx, rfl⟩⟩
    obtain ⟨_, ⟨y, hy, rfl⟩, _, ⟨n, rfl⟩, he⟩ := AddSubgroup.mem_sup.mp hx
    change y.val + n • t = x.val at he
    have hn := congrArg d he
    rw [map_add, map_zsmul, AddMonoidHom.mem_ker.mp y.property,
      AddMonoidHom.mem_ker.mp x.property, zero_add, zsmul_eq_mul, Int.cast_id] at hn
    rw [(mul_eq_zero.mp hn).resolve_right ht.ne', zero_smul, add_zero] at he
    exact (show y = x from Subtype.ext he) ▸ hy

variable {D : Type*} [AddCommGroup D] (δ : B →+ D) (r : d.ker →+ δ.ker)
    (hr : ∀ x, (r x).val = ρ x.val)
    (he : ∀ U : OpenAddSubgroup A, U.toAddSubgroup.map d ≠ ⊥ → Corresponds ρ U.toAddSubgroup)

include hr he in
/-- Kerz–Schmidt 8.10. Density of the degree-zero image gives uniqueness,
while intersection with the kernel of arithmetic degree gives existence. -/
theorem corresponds_degree_zero [CompactSpace δ.ker] (hc : Continuous d) {t : A}
    (ht : 0 < d t) (hd : DenseRange r) (K : OpenAddSubgroup d.ker) :
    Corresponds r K.toAddSubgroup := by
  obtain ⟨U, hu, huK⟩ := exists_open_of_degree_zero d hc ht K
  obtain ⟨V, hv, _⟩ := (he U hu).1
  apply corresponds_of_dense r _ hd
  refine ⟨OpenAddSubgroup.comap δ.ker.subtype continuous_subtypeVal V, ?_⟩
  rw [← huK, ← hv]
  ext x
  change (r x).val ∈ V ↔ ρ x.val ∈ V
  rw [hr]

include he in
omit [IsTopologicalAddGroup B] in
/-- Detection of degree zero gives the kernel bound on the entire group,
without an assumption of compactness on the degree-zero source. -/
theorem ker_le_open_of_correspondence (hc : Continuous d) {t : A} (ht : 0 < d t)
    (hk : ρ.ker ≤ d.ker) (H : OpenAddSubgroup A) : ρ.ker ≤ H.toAddSubgroup := by
  let K := OpenAddSubgroup.comap d.ker.subtype continuous_subtypeVal H
  obtain ⟨U, hu, huK⟩ := exists_open_of_degree_zero d hc ht K
  obtain ⟨V, hv, _⟩ := (he U hu).1
  intro x hx
  change (⟨x, hk hx⟩ : d.ker) ∈ K.toAddSubgroup
  rw [← huK, ← hv]
  change ρ x ∈ V
  rw [AddMonoidHom.mem_ker.mp hx]
  exact V.zero_mem

end ProCGroups.Abelian
