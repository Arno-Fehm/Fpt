import Fpt.References.MilneConstant.TateThetaBilinear

/-! Torsion transitions and the symmetric line bundle comparison for the theta pairing. -/

namespace Fpt.MilneConstant

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open MonoidalCategory CartesianMonoidalCategory MonObj Scheme.Modules

universe u
noncomputable section

variable {k : Type u} [Field k]
variable (A : Over (Spec (.of k))) [GrpObj A] [IsAbelianVariety A]

/-- Rational sections killed by multiplication by `m`. -/
abbrev thetaTorsion (m : ℕ) : Subgroup (𝟙_ (Over (Spec (.of k))) ⟶ A) :=
  (powMonoidHom m).ker

/-- The transition from `rm`-torsion to `m`-torsion is multiplication by `r`. -/
def thetaTorsionTransition (r m : ℕ) : thetaTorsion A (r * m) →* thetaTorsion A m :=
  ((powMonoidHom r).comp (thetaTorsion A (r * m)).subtype).codRestrict
    (thetaTorsion A m) fun x => by
      change (x.val ^ r) ^ m = 1
      rw [← pow_mul]
      exact x.property

@[simp] theorem thetaTorsionTransition_val (r m : ℕ) (x : thetaTorsion A (r * m)) :
    (thetaTorsionTransition A r m x).val = x.val ^ r := rfl

/-- Multiplication by `r` is equivariant for the torsion transition on translations. -/
theorem translateSection_comp_npow (x : 𝟙_ (Over (Spec (.of k))) ⟶ A) (r : ℕ) :
    translateSection x ≫ (𝟙 A ^ r) = (𝟙 A ^ r) ≫ translateSection (x ^ r) := by
  simp only [translateSection, MonObj.comp_pow, Category.comp_id, MonObj.comp_mul,
    ← Category.assoc, comp_toUnit, mul_pow]

private theorem skeleton_tensorPow {X : Scheme.{u}} (M : X.Modules) (m : ℕ) :
    toSkeleton (M.tensorPow m) = toSkeleton M ^ m := by
  induction m with
  | zero => rfl
  | succ m ih => rw [tensorPow_succ, Skeleton.toSkeleton_tensorObj, ih, pow_succ']

/-- The symmetric line bundle on the lower torsion level pulls back to the
`r`th tensor power of the corresponding bundle on the higher level. -/
theorem nonempty_iso_thetaLevel_pullback (M : A.left.Modules) [M.IsInvertible]
    (hsymm : Nonempty (overPullback ι[A] M ≅ M)) (r m : ℕ) :
    Nonempty (overPullback (𝟙 A ^ r) (M.tensorPow m) ≅
      (M.tensorPow (r * m)).tensorPow r) := by
  obtain ⟨e⟩ := nonempty_iso_overPullback_npow_id A M hsymm r
  obtain ⟨e'⟩ := nonempty_pullback_tensorPow_iso (𝟙 A ^ r).left M m
  have h : toSkeleton (((overPullback (𝟙 A ^ r) M).tensorPow m)) =
      toSkeleton ((M.tensorPow (r * m)).tensorPow r) := by
    simp only [skeleton_tensorPow, toSkeleton_eq_toSkeleton_iff.2 ⟨e⟩, ← pow_mul]
    congr 1
    ring
  exact ⟨e' ≪≫ (toSkeleton_eq_toSkeleton_iff.1 h).some⟩

end
end Fpt.MilneConstant
