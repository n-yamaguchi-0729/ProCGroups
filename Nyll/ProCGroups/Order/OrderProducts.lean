/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.Order.OrderLimits

/-!
# Supernatural order of an arbitrary direct product

Imposing the identity in one more coordinate multiplies the index by
the order of that coordinate group. The kernels of the finite-coordinate
projections then form a filtered family with trivial intersection.
-/

@[expose] public section

namespace ProCGroups

variable {ι : Type*} (G : ι → Type*) [∀ i, Group (G i)]

/-- Kernel of the projection of a product onto a finite set of coordinates. -/
private def coordinateKernel (s : Finset ι) : Subgroup (∀ i, G i) :=
  ⨅ i ∈ s, (Pi.evalMonoidHom G i).ker

private theorem mem_coordinateKernel {x : ∀ i, G i} {s : Finset ι} :
    x ∈ coordinateKernel G s ↔ ∀ i ∈ s, x i = 1 := by
  simp only [coordinateKernel, Subgroup.mem_iInf, MonoidHom.mem_ker]
  rfl

private theorem coordinateKernel_antitone : Antitone (coordinateKernel G) :=
  fun _ _ h _ hx ↦ (mem_coordinateKernel G).mpr fun i hi ↦
    (mem_coordinateKernel G).mp hx i (h hi)

variable [∀ i, TopologicalSpace (G i)] [∀ i, T2Space (G i)]

private theorem isClosed_coordinateKernel (s : Finset ι) :
    IsClosed (coordinateKernel G s : Set (∀ i, G i)) := by
  simp only [coordinateKernel, Subgroup.coe_iInf]
  exact isClosed_iInter fun i ↦ isClosed_iInter fun _ ↦
    isClosed_singleton.preimage (continuous_apply i)

variable [∀ i, IsTopologicalGroup (G i)] [∀ i, CompactSpace (G i)]
  [∀ i, TotallyDisconnectedSpace (G i)]

private theorem index_coordinateKernel (s : Finset ι) :
    supernaturalIndex (coordinateKernel G s) = ∑ i ∈ s, supernaturalOrder (G i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    have he : coordinateKernel G ∅ = ⊤ := top_unique fun _ _ ↦
      (mem_coordinateKernel G).mpr fun i hi ↦ (Finset.notMem_empty i hi).elim
    rw [he, supernaturalIndex_of_isOpen (H := ⊤) isOpen_univ, Subgroup.index_top,
      Supernatural.ofNat_one, Finset.sum_empty]
  | @insert i s hi ih =>
    let K := coordinateKernel G s
    have : CompactSpace K := isCompact_iff_compactSpace.mp (isClosed_coordinateKernel G s).isCompact
    let f : K →ₜ* G i := ⟨(Pi.evalMonoidHom G i).comp K.subtype,
      (continuous_apply i).comp continuous_subtypeVal⟩
    have hf : Function.Surjective f := by
      intro x
      have hx : Pi.mulSingle i x ∈ K := (mem_coordinateKernel G).mpr fun j hj ↦
        Pi.mulSingle_eq_of_ne (fun h : j = i ↦ hi (h ▸ hj)) x
      exact ⟨⟨Pi.mulSingle i x, hx⟩, Pi.mulSingle_eq_same i x⟩
    have he : (coordinateKernel G (insert i s)).subgroupOf K = f.toMonoidHom.ker := by
      ext x
      change x.val ∈ coordinateKernel G (insert i s) ↔ x.val i = 1
      rw [mem_coordinateKernel]
      refine ⟨fun h ↦ h i (Finset.mem_insert_self _ _), fun hx j hj ↦ ?_⟩
      rcases Finset.mem_insert.mp hj with rfl | h
      · exact hx
      · exact (mem_coordinateKernel G).mp x.property _ h
    have hle := coordinateKernel_antitone G (Finset.subset_insert i s)
    rw [supernaturalIndex_tower hle, ih, he, supernaturalIndex_ker f hf,
      Finset.sum_insert hi, add_comm]

/-- **Ribes–Zalesskii, Proposition 2.3.2(g).** The supernatural order of
an unrestricted product of profinite groups is the product of their orders. -/
theorem supernaturalOrder_pi :
    supernaturalOrder (∀ i, G i) = Supernatural.product (fun i ↦ supernaturalOrder (G i)) := by
  classical
  have hd : Directed (· ≥ ·) (coordinateKernel G) := fun s t ↦
    ⟨s ∪ t, coordinateKernel_antitone G Finset.subset_union_left,
      coordinateKernel_antitone G Finset.subset_union_right⟩
  have he : iInf (coordinateKernel G) = ⊥ := by
    refine bot_unique fun x hx ↦ Subgroup.mem_bot.mpr (funext fun i ↦ ?_)
    exact (mem_coordinateKernel G).mp (Subgroup.mem_iInf.mp hx {i}) i (Finset.mem_singleton_self _)
  rw [supernaturalOrder, ← he, supernaturalIndex_iInf (isClosed_coordinateKernel G) hd]
  exact iSup_congr (index_coordinateKernel G)

end ProCGroups
