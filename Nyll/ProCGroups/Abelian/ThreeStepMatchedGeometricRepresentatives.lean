/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.Abelian.ArithmeticThreeStepCovers

/-! # Chosen geometric representatives in the original three-step comparison -/

public section

noncomputable section

open ProCGroups ProCGroups.Abelian.MixedAbelianProSigma

namespace ProCGroups

universe u v

/-- A geometric source representative has a geometric target representative
among the matching lifts of the cover. Its arithmetic label is forced to
be trivial by the named arithmetic projection and scalar restriction. -/
theorem exists_matched_geometric_cover_representative
    {A B P Q C D : Type u} {Γ Δ : Type v}
    [Group A] [Group B] [Group P] [Group Q] [Group C] [Group D] [Group Γ] [Group Δ]
    [TopologicalSpace P] [TopologicalSpace Q] [IsTopologicalGroup P] [IsTopologicalGroup Q]
    [TopologicalSpace Γ] [T2Space Γ]
    (p : P →ₜ* Γ) (q : Q →ₜ* Γ)
    (pA : A →* Δ) (qB : B →* Δ) (r : Δ →* Γ) (hr : Function.Injective r)
    (i : A →* P) (j : B →* Q)
    (hp : p.toMonoidHom.comp i = r.comp pA) (hq : q.toMonoidHom.comp j = r.comp qB)
    (a : C →* A) (b : D →* B)
    (ha : a.range = pA.ker) (hb : b.range = qB.ker)
    (Φ : ArithmeticThreeStepQuotient p.ker ≃ₜ* ArithmeticThreeStepQuotient q.ker)
    (hΦ : ∀ z, arithmeticThreeStepProjection q (Φ z) = arithmeticThreeStepProjection p z)
    (hLift : ∀ u : A, ∃ v : B,
      arithmeticThreeStepMk q.ker (j v) = Φ (arithmeticThreeStepMk p.ker (i u))) :
    ∀ u : C, ∃ v : D,
      arithmeticThreeStepMk q.ker (j (b v)) = Φ (arithmeticThreeStepMk p.ker (i (a u))) := by
  intro u
  obtain ⟨v, hv⟩ := hLift (a u)
  have hSame : q (j v) = p (i (a u)) := by
    have h := congrArg (arithmeticThreeStepProjection q) hv
    rw [hΦ, arithmeticThreeStepProjection_apply_mk, arithmeticThreeStepProjection_apply_mk] at h
    exact h
  have hSource : pA (a u) = 1 := by
    change a u ∈ pA.ker
    rw [← ha]
    exact ⟨u, rfl⟩
  have hTarget : v ∈ qB.ker := by
    change qB v = 1
    apply hr
    rw [map_one]
    exact (DFunLike.congr_fun hq v).symm.trans
      (hSame.trans ((DFunLike.congr_fun hp (a u)).trans (by
        change r (pA (a u)) = 1
        rw [hSource, map_one])))
  obtain ⟨w, hw⟩ := hb.symm ▸ hTarget
  exact ⟨w, (congrArg (fun z => arithmeticThreeStepMk q.ker (j z)) hw).trans hv⟩

end ProCGroups
