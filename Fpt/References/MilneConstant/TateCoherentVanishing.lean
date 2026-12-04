import WeilConjectures.AlgebraicGeometry.AbelianVariety.Isogeny
import WeilConjectures.AlgebraicGeometry.Cohomology.Affine.AffineMorphism
import WeilConjectures.AlgebraicGeometry.Cohomology.Serre

/-! Serre vanishing and the coherent summand of a multiplication isogeny. -/

namespace Fpt.MilneConstant

open CategoryTheory AlgebraicGeometry MonoidalCategory MonObj Scheme Scheme.Modules

universe u

noncomputable section

/-- Cohomology of an invertible module is a summand of the cohomology of its pullback along an
affine morphism when the target's structure sheaf is a summand of the pushed-forward unit. -/
theorem subsingleton_H_of_affine_unit_retract {k : Type u} [Field k] {X Y : Scheme.{u}}
    [X.Over (Spec (.of k))] [Y.Over (Spec (.of k))]
    (f : X ⟶ Y) [f.IsOver (Spec (.of k))] [IsAffineHom f]
    (i : 𝟙_ Y.Modules ⟶ (pushforward f).obj (𝟙_ X.Modules))
    (p : (pushforward f).obj (𝟙_ X.Modules) ⟶ 𝟙_ Y.Modules) (h : i ≫ p = 𝟙 _)
    (M : Y.Modules) [M.IsInvertible] (q : ℕ)
    (hvan : Subsingleton (((Scheme.Modules.pullback f).obj M).H q)) : Subsingleton (M.H q) := by
  let F := (Scheme.Modules.pullback f).obj M
  have : F.IsQuasicoherent := IsInvertible.isQuasicoherent F
  obtain ⟨e⟩ := nonempty_cohomologyFunctor_iso_pushforward_of_isAffineHom k f q
  let eH : F.H q ≃ₗ[k] ((pushforward f).obj F).H q := (e.app ⟨F, inferInstance⟩).toLinearEquiv
  have : Subsingleton (F.H q) := hvan
  have : Subsingleton (((pushforward f).obj F).H q) := eH.symm.injective.subsingleton
  obtain ⟨pf⟩ := nonempty_pushforward_pullback_iso f M
  have : Subsingleton (((pushforward f).obj (𝟙_ X.Modules) ⊗ M).H q) :=
    (H.mapLinearEquiv pf.symm q).injective.subsingleton
  have hcomp : (i ▷ M) ≫ (p ▷ M) = 𝟙 (𝟙_ Y.Modules ⊗ M) := by
    rw [← comp_whiskerRight, h, id_whiskerRight]
  have hleft : Function.LeftInverse (H.map (p ▷ M) q) (H.map (i ▷ M) q) := by
    intro x
    rw [← H.map_comp_apply, hcomp, H.map_id_apply]
  have : Subsingleton ((𝟙_ Y.Modules ⊗ M).H q) := hleft.injective.subsingleton
  exact (H.mapLinearEquiv (λ_ M).symm q).injective.subsingleton

private def tensorPowCongr {X : Scheme.{u}} {L M : X.Modules} (e : L ≅ M) :
    (n : ℕ) → L.tensorPow n ≅ M.tensorPow n
  | 0 => Iso.refl _
  | n + 1 => e ⊗ᵢ tensorPowCongr e n

/-- A symmetric ample module on an abelian variety has no positive cohomology in its positive
powers as soon as the coherent structure-sheaf summand is available along arbitrarily large
multiplication maps. -/
theorem subsingleton_H_tensorPow_of_unbounded_unit_retract {k : Type u} [Field k]
    (A : Over (Spec (.of k))) [GrpObj A] [IsAbelianVariety A]
    (L : A.left.Modules) (hL : IsAmple A.hom L)
    (hsymm : Nonempty (overPullback ι[A] L ≅ L))
    (hsplit : ∀ r : ℕ, ∃ m ≥ r,
      ∃ (i : 𝟙_ A.left.Modules ⟶ (pushforward (𝟙 A ^ m).left).obj (𝟙_ A.left.Modules))
        (p : (pushforward (𝟙 A ^ m).left).obj (𝟙_ A.left.Modules) ⟶ 𝟙_ A.left.Modules),
        i ≫ p = 𝟙 _) :
    ∀ n : ℕ, 0 < n → ∀ q : ℕ, 0 < q → Subsingleton ((L.tensorPow n).H q) := by
  intro n hn q hq
  let : A.left.Over (Spec (.of k)) := ⟨A.hom⟩
  have : L.IsInvertible := hL.isInvertible
  have := SheafOfModules.isQuasicoherent_unit (R := A.left.ringCatSheaf)
  have := IsInvertible.sheafOfModules_isInvertible (𝟙_ A.left.Modules)
  obtain ⟨N, hN⟩ := exists_subsingleton_H_tensorObj_tensorPow k A.hom L hL (𝟙_ A.left.Modules)
  obtain ⟨m, hm, i, p, hip⟩ := hsplit (max 1 N)
  have hm₁ : 1 ≤ m := (le_max_left 1 N).trans hm
  have hmN : N ≤ m := (le_max_right 1 N).trans hm
  have hdeg : N ≤ m ^ 2 * n := calc
    N ≤ m := hmN
    _ = m * 1 := (Nat.mul_one m).symm
    _ ≤ m * m := Nat.mul_le_mul_left m hm₁
    _ = m ^ 2 * 1 := by rw [pow_two, Nat.mul_one]
    _ ≤ _ := Nat.mul_le_mul_left (m ^ 2) hn
  let f := (𝟙 A ^ m).left
  have : IsFinite f := isFinite_npow_id A m (by omega)
  have : f.IsOver (Spec (.of k)) := ⟨Over.w (𝟙 A ^ m)⟩
  obtain ⟨e⟩ := nonempty_iso_overPullback_npow_id A L hsymm m
  obtain ⟨epull⟩ := nonempty_pullback_tensorPow_iso f L n
  let e' : (Scheme.Modules.pullback f).obj (L.tensorPow n) ≅ L.tensorPow (m ^ 2 * n) :=
    epull ≪≫ tensorPowCongr e n ≪≫ (L.tensorPowMulIso (m ^ 2) n).symm
  have : Subsingleton ((𝟙_ A.left.Modules ⊗ L.tensorPow (m ^ 2 * n)).H q) :=
    hN _ hdeg q hq
  have hvan : Subsingleton (((Scheme.Modules.pullback f).obj (L.tensorPow n)).H q) :=
    (H.mapLinearEquiv (e' ≪≫ (λ_ _).symm) q).injective.subsingleton
  exact subsingleton_H_of_affine_unit_retract (k := k) f i p hip _ q hvan

end
end Fpt.MilneConstant
