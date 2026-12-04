/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729).
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.Abelian.ArithmeticThreeStepCovers

/-!
# Three-step quotients under original marked group comparisons

A comparison of the original arithmetic groups transports the geometric
third derived subgroup. The quotient comparison retains each original
representative and its arithmetic label, including the literal inverse
image of a covering subgroup. This applies to native geometric repointing.
-/

@[expose] public section

noncomputable section

namespace ProCGroups.Abelian.MixedAbelianProSigma

open FiniteStepSolvableQuotients

universe u v w

variable {P : Type u} {Q : Type v}
  [Group P] [TopologicalSpace P] [IsTopologicalGroup P]
  [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q]
  {Γ : Type w} [Group Γ] [TopologicalSpace Γ]
  (πP : P →ₜ* Γ) (πQ : Q →ₜ* Γ) (b : P ≃ₜ* Q)
  (hb : ∀ x, πQ (b x) = πP x)

include hb in
/-- An original marked equivalence preserves the embedded third geometric
commutator, using its actual restriction to the geometric kernels. -/
theorem arithmeticThirdDerived_map_of_markedEquiv :
    (arithmeticThirdDerived πP.toMonoidHom.ker).map b.toMulEquiv.toMonoidHom =
      arithmeticThirdDerived πQ.toMonoidHom.ker := by
  let D := πP.toMonoidHom.ker
  let E := πQ.toMonoidHom.ker
  let e : D ≃ₜ* E := subgroupEquivOfMem b D E (fun x => by
    change πP x = 1 ↔ πQ (b x) = 1
    rw [hb])
  apply Subgroup.ext
  intro y
  constructor
  · rintro ⟨x, ⟨d, hd, rfl⟩, rfl⟩
    exact ⟨e d, topDerived_map_le
      (ContinuousMonoidHom.toContinuousMonoidHom e) 3 ⟨d, hd, rfl⟩, rfl⟩
  · rintro ⟨d, hd, rfl⟩
    refine ⟨b.symm d.val, ?_, b.apply_symm_apply d.val⟩
    exact ⟨e.symm d, topDerived_map_le
      (ContinuousMonoidHom.toContinuousMonoidHom e.symm) 3 ⟨d, hd, rfl⟩, rfl⟩

/-- The three-step comparison induced by the specified original marked
arithmetic equivalence. -/
def arithmeticThreeStepCongr :
    ArithmeticThreeStepQuotient πP.toMonoidHom.ker ≃ₜ*
      ArithmeticThreeStepQuotient πQ.toMonoidHom.ker :=
  QuotientGroup.congrₜ (arithmeticThirdDerived πP.toMonoidHom.ker)
    (arithmeticThirdDerived πQ.toMonoidHom.ker) b
    (arithmeticThirdDerived_map_of_markedEquiv πP πQ b hb)

/-- Quotient repointing keeps the specified original representative. -/
@[simp] theorem arithmeticThreeStepCongr_apply_mk (x : P) :
    arithmeticThreeStepCongr πP πQ b hb (arithmeticThreeStepMk πP.toMonoidHom.ker x) =
      arithmeticThreeStepMk πQ.toMonoidHom.ker (b x) := rfl

/-- The repointed quotient comparison preserves the original arithmetic label. -/
theorem arithmeticThreeStepCongr_over_base
    (x : ArithmeticThreeStepQuotient πP.toMonoidHom.ker) :
    arithmeticThreeStepProjection πQ (arithmeticThreeStepCongr πP πQ b hb x) =
      arithmeticThreeStepProjection πP x := by
  obtain ⟨z, rfl⟩ := QuotientGroup.mk'_surjective (arithmeticThirdDerived πP.toMonoidHom.ker) x
  exact hb z

/-- Inverse-image transport in the quotient is precisely inverse-image
transport of the original covering subgroup. -/
theorem threeStepCoverPreimage_arithmeticThreeStepCongr
    (H : OpenSubgroup (ArithmeticThreeStepQuotient πQ.toMonoidHom.ker)) :
    (threeStepCoverPreimage πP (preimageOpenSubgroup
      (ContinuousMonoidHom.toContinuousMonoidHom (arithmeticThreeStepCongr πP πQ b hb))
        H)).toSubgroup =
      (threeStepCoverPreimage πQ H).toSubgroup.comap b.toMulEquiv.toMonoidHom := by
  ext x
  rfl


section PairedRepointing

variable {S₀ T₀ Sn Tn : Type*}
  [Group S₀] [TopologicalSpace S₀] [IsTopologicalGroup S₀] [CompactSpace S₀] [T2Space S₀]
  [Group T₀] [TopologicalSpace T₀] [IsTopologicalGroup T₀] [CompactSpace T₀] [T2Space T₀]
  [Group Sn] [TopologicalSpace Sn] [IsTopologicalGroup Sn] [CompactSpace Sn] [T2Space Sn]
  [Group Tn] [TopologicalSpace Tn] [IsTopologicalGroup Tn] [CompactSpace Tn] [T2Space Tn]
  [T2Space Γ]
  (πS₀ : S₀ →ₜ* Γ) (πT₀ : T₀ →ₜ* Γ) (πSn : Sn →ₜ* Γ) (πTn : Tn →ₜ* Γ)
  (βS : ArithmeticThreeStepQuotient πSn.toMonoidHom.ker ≃ₜ*
    ArithmeticThreeStepQuotient πS₀.toMonoidHom.ker)
  (βT : ArithmeticThreeStepQuotient πTn.toMonoidHom.ker ≃ₜ*
    ArithmeticThreeStepQuotient πT₀.toMonoidHom.ker)
  (hβS : ∀ g, arithmeticThreeStepProjection πS₀ (βS g) = arithmeticThreeStepProjection πSn g)
  (hβT : ∀ g, arithmeticThreeStepProjection πT₀ (βT g) = arithmeticThreeStepProjection πTn g)
  (e : ArithmeticThreeStepQuotient πS₀.toMonoidHom.ker ≃ₜ*
    ArithmeticThreeStepQuotient πT₀.toMonoidHom.ker)
  (he : ∀ g, arithmeticThreeStepProjection πT₀ (e g) = arithmeticThreeStepProjection πS₀ g)
  (H : OpenSubgroup (ArithmeticThreeStepQuotient πS₀.toMonoidHom.ker))

include hβS hβT he in
omit [CompactSpace S₀] [T2Space S₀] [CompactSpace T₀] [T2Space T₀]
  [CompactSpace Sn] [T2Space Sn] [CompactSpace Tn] [T2Space Tn] [T2Space Γ] in
/-- Simultaneously repointing the two original groups preserves the marked
isomorphism and the actual matching cover. The target cover-group inclusion
can be transported to the literal subgroup required by the native endpoint
without changing its underlying original group homomorphism. -/
theorem paired_threeStep_repointing_cover_transport :
    let en := βS.trans (e.trans βT.symm)
    let HS := preimageOpenSubgroup (ContinuousMonoidHom.toContinuousMonoidHom βS) H
    let HT := preimageOpenSubgroup (ContinuousMonoidHom.toContinuousMonoidHom βT)
      (transportThreeStepCover πS₀ πT₀ e H)
    (∀ g, arithmeticThreeStepProjection πTn (en g) = arithmeticThreeStepProjection πSn g) ∧
      transportThreeStepCover πSn πTn en HS = HT ∧
      ∀ {A : Type*} [Group A] [TopologicalSpace A]
        (a : A →ₜ* Tn) (eA : A ≃ₜ* threeStepCoverPreimage πTn HT),
        (∀ z, (eA z : Tn) = a z) →
        ∃ eN : A ≃ₜ* threeStepCoverPreimage πTn (transportThreeStepCover πSn πTn en HS),
          ∀ z, (eN z : Tn) = a z := by
  intro en HS HT
  have hen (g) : arithmeticThreeStepProjection πTn (en g) =
      arithmeticThreeStepProjection πSn g := by
    have hT := hβT (βT.symm (e (βS g)))
    rw [βT.apply_symm_apply] at hT
    exact hT.symm.trans ((he (βS g)).trans (hβS g))
  have hHT : transportThreeStepCover πSn πTn en HS = HT := by
    ext z
    change βS (βS.symm (e.symm (βT z))) ∈ H ↔ e.symm (βT z) ∈ H
    rw [βS.apply_symm_apply]
  refine ⟨hen, hHT, ?_⟩
  intro A hgroup htop a eA heA
  rw [hHT]
  exact ⟨eA, heA⟩

end PairedRepointing

end ProCGroups.Abelian.MixedAbelianProSigma
