/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.NormalSubgroups.SimpleProducts.Coordinates

/-!
# Normal subgroups and nonabelian coordinates

The projection of a normal subgroup to a nonabelian simple coordinate
is nontrivial if and only if the entire corresponding coordinate subgroup
is contained in it. This assertion is purely algebraic.
-/

@[expose] public section

namespace ProCGroups.NormalSubgroups.SimpleProduct

open scoped commutatorElement

variable {ι : Type*} {S : ι → Type*} [∀ i, Group (S i)]
  (K : Subgroup (∀ i, S i))

/-- Indices on which some element of the subgroup has a nontrivial coordinate. -/
def active : Set ι := {i | ∃ x ∈ K, x i ≠ 1}

variable {K} {i : ι}

/-- An index is active precisely when the coordinate image is nontrivial. -/
theorem mem_active_iff : i ∈ active K ↔ K.map (Pi.evalMonoidHom S i) ≠ ⊥ := by
  rw [Ne, Subgroup.map_eq_bot_iff, not_le_iff_exists_mem_notMem]
  rfl

/-- Each element of a subgroup is supported on the active coordinates. -/
theorem eq_one_of_not_active (hi : i ∉ active K) {x : ∀ i, S i} (hx : x ∈ K) :
    x i = 1 := by
  by_contra hne
  exact hi ⟨x, hx, hne⟩

variable [K.Normal] [IsSimpleGroup (S i)]

/-- A nontrivial projection of a normal subgroup to a simple coordinate is surjective. -/
theorem surjective_eval_of_active (hi : i ∈ active K) :
    Function.Surjective ((Pi.evalMonoidHom S i).comp K.subtype) := by
  classical
  obtain ⟨x, hx, hne⟩ := hi
  exact FiniteGroupClass.surjective_restrict_of_simple K (f := Pi.evalMonoidHom S i)
    (fun y ↦ ⟨Pi.mulSingle i y, Pi.mulSingle_eq_same i y⟩) hx hne

/-- **Ribes–Zalesskii, Lemma 8.2.4(a).** A nonabelian simple factor lies
in a normal subgroup exactly when the projection is nontrivial. -/
theorem mulSingle_mem_iff [DecidableEq ι] (hn : IsNoncommutativeGroup (S i)) :
    (∀ a : S i, Pi.mulSingle i a ∈ K) ↔ i ∈ active K := by
  constructor
  · intro h
    obtain ⟨a, ha⟩ := exists_ne (1 : S i)
    exact ⟨_, h a, by rw [Pi.mulSingle_eq_same]; exact ha⟩
  intro hi
  let L := K.comap (MonoidHom.mulSingle S i)
  rcases Subgroup.Normal.eq_bot_or_eq_top L with h | h
  · exfalso
    apply hn
    rw [commutator_eq_bot_iff, isMulCommutative_iff]
    intro a b
    obtain ⟨y, hy⟩ := surjective_eval_of_active hi b
    change y.val i = b at hy
    have he : Pi.mulSingle i ⁅a, b⁆ = ⁅Pi.mulSingle i a, y.val⁆ := by
      funext j
      by_cases hji : j = i
      · subst j
        rw [Pi.mulSingle_eq_same, commutatorElement_def, commutatorElement_def]
        simp only [Pi.mul_apply, Pi.inv_apply, Pi.mulSingle_eq_same, hy]
      · rw [Pi.mulSingle_eq_of_ne hji, commutatorElement_def]
        simp only [Pi.mul_apply, Pi.inv_apply, Pi.mulSingle_eq_of_ne hji, inv_one, one_mul,
          mul_one, mul_inv_cancel]
    have hm : ⁅a, b⁆ ∈ L := by
      change Pi.mulSingle i ⁅a, b⁆ ∈ K
      rw [he, commutatorElement_def]
      exact K.mul_mem (Subgroup.Normal.conj_mem _ y.property _) (K.inv_mem y.property)
    exact commutatorElement_eq_one_iff_mul_comm.mp ((L.eq_bot_iff_forall.mp h) _ hm)
  · intro a
    exact show a ∈ L from h.symm ▸ Subgroup.mem_top a

end ProCGroups.NormalSubgroups.SimpleProduct
