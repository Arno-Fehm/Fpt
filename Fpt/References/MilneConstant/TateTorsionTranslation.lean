import WeilConjectures.AlgebraicGeometry.AbelianVariety.Cube
import WeilConjectures.AlgebraicGeometry.Picard.Defs
import WeilConjectures.AlgebraicGeometry.Picard.Group

/-! Invariance under torsion translation of the line bundle used in Tate's quotient. -/

namespace Fpt.MilneConstant

open CategoryTheory Limits AlgebraicGeometry
open MonoidalCategory CartesianMonoidalCategory MonObj Scheme Scheme.Modules

universe u
noncomputable section

variable {k : Type u} [Field k]
variable {A : Over (Spec (.of k))} [GrpObj A] [IsAbelianVariety A]

/-- Translation of an abelian variety by a rational section. -/
def translateSection (x : 𝟙_ (Over (Spec (.of k))) ⟶ A) : A ⟶ A :=
  𝟙 A * (toUnit A ≫ x)

private lemma skeletonPullbackComp {B C D : Over (Spec (.of k))} (s : B ⟶ C)
    (g : C ⟶ D) (L : D.left.Modules) :
    toSkeleton (overPullback s (overPullback g L)) =
      toSkeleton (overPullback (s ≫ g) L) :=
  toSkeleton_eq_toSkeleton_iff.2 ⟨(pullbackComp s.left g.left).app L⟩

private lemma skeletonPullbackTensor {B C : Over (Spec (.of k))} (s : B ⟶ C)
    (M N : C.left.Modules) :
    toSkeleton (overPullback s (M ⊗ N)) =
      toSkeleton (overPullback s M) * toSkeleton (overPullback s N) := by
  rw [← Skeleton.toSkeleton_tensorObj]
  exact toSkeleton_eq_toSkeleton_iff.2 (nonempty_pullback_tensorObj_iso _ _ _)

private lemma skeletonCube (L : A.left.Modules) [L.IsInvertible]
    {B : Over (Spec (.of k))} (a b c : B ⟶ A) :
    toSkeleton (overPullback (a * b * c) L) * (toSkeleton (overPullback a L) *
        (toSkeleton (overPullback b L) * toSkeleton (overPullback c L))) =
      toSkeleton (overPullback (a * b) L) *
        (toSkeleton (overPullback (a * c) L) * toSkeleton (overPullback (b * c) L)) := by
  obtain ⟨e⟩ := nonempty_iso_cube A L
  have h :=
    toSkeleton_eq_toSkeleton_iff.2 ⟨(Scheme.Modules.pullback (lift (lift a b) c).left).mapIso e⟩
  simpa only [skeletonPullbackTensor, skeletonPullbackComp, comp_mul,
    lift_fst_assoc, lift_fst, lift_snd] using h

private lemma picMapCube (L : A.left.Pic) {B : Over (Spec (.of k))} (a b c : B ⟶ A) :
    Pic.map (a * b * c).left L *
        (Pic.map a.left L * (Pic.map b.left L * Pic.map c.left L)) =
      Pic.map (a * b).left L *
        (Pic.map (a * c).left L * Pic.map (b * c).left L) := by
  apply Subtype.ext
  simp only [Pic.mul_def]
  exact skeletonCube ((fromSkeleton A.left.Modules).obj L.val) a b c

omit [GrpObj A] [IsAbelianVariety A] in
private lemma picMapConstant (L : A.left.Pic) {B : Over (Spec (.of k))}
    (x : 𝟙_ (Over (Spec (.of k))) ⟶ A) :
    Pic.map (toUnit B ≫ x).left L = 1 := by
  change Pic.map ((toUnit B).left ≫ x.left) L = 1
  have h : Pic.map x.left L = 1 :=
    @Subsingleton.elim (Spec (.of k)).Pic (Pic.subsingleton_spec_field k) _ _
  rw [Pic.map_comp, h, Pic.map_one]

/-- The theorem of the square for translations, in the Picard group. -/
theorem translation_pic_square (L : A.left.Pic) (x y : 𝟙_ (Over (Spec (.of k))) ⟶ A) :
    Pic.map (translateSection (x * y)).left L * L =
      Pic.map (translateSection x).left L * Pic.map (translateSection y).left L := by
  have h := picMapCube L (𝟙 A) (toUnit A ≫ x) (toUnit A ≫ y)
  rw [_root_.mul_assoc, ← MonObj.comp_mul, picMapConstant, picMapConstant, picMapConstant] at h
  simpa only [_root_.mul_one, Over.id_left, Pic.map_id, translateSection] using h

/-- Translation differences of a line bundle form a homomorphism on rational sections. -/
def translationDifference (L : A.left.Pic) : (𝟙_ (Over (Spec (.of k))) ⟶ A) →* A.left.Pic where
  toFun x := Pic.map (translateSection x).left L / L
  map_one' := by
    change Pic.map (translateSection (1 : 𝟙_ (Over (Spec (.of k))) ⟶ A)).left L / L = 1
    rw [translateSection, MonObj.comp_one, _root_.mul_one, Over.id_left, Pic.map_id, div_self']
  map_mul' x y := by
    change Pic.map (translateSection (x * y)).left L / L =
      Pic.map (translateSection x).left L / L * (Pic.map (translateSection y).left L / L)
    calc
      _ = (Pic.map (translateSection (x * y)).left L * L) / (L * L) := by
        rw [← div_mul_div_comm, div_self', _root_.mul_one]
      _ = _ := by rw [translation_pic_square, div_mul_div_comm]

/-- An `m`-torsion section fixes the `m`th power of any line-bundle class. -/
theorem pic_map_translateSection_pow (L : A.left.Pic)
    (x : 𝟙_ (Over (Spec (.of k))) ⟶ A) (m : ℕ) (hx : x ^ m = 1) :
    Pic.map (translateSection x).left (L ^ m) = L ^ m := by
  have h := (map_pow (translationDifference L) x m).symm.trans
    (by rw [hx, map_one])
  change (Pic.map (translateSection x).left L / L) ^ m = 1 at h
  rw [div_pow] at h
  simpa only [Pic.mapHom_apply] using
    (map_pow (Pic.mapHom (translateSection x).left) L m).trans (div_eq_one.mp h)

private theorem pic_ofIsInvertible_tensorPow {X : Scheme.{u}}
    (L : X.Modules) [L.IsInvertible] (m : ℕ) :
    Pic.ofIsInvertible (L.tensorPow m) = Pic.ofIsInvertible L ^ m := by
  induction m with
  | zero => rfl
  | succ m ih =>
      change Pic.ofIsInvertible (L ⊗ L.tensorPow m) = _
      rw [Pic.ofIsInvertible_tensorObj, ih, pow_succ']

/-- Every `m`-torsion translation preserves the `m`th tensor power of an invertible module. -/
theorem nonempty_iso_translateSection_tensorPow (L : A.left.Modules) [L.IsInvertible]
    (x : 𝟙_ (Over (Spec (.of k))) ⟶ A) (m : ℕ) (hx : x ^ m = 1) :
    Nonempty (overPullback (translateSection x) (L.tensorPow m) ≅ L.tensorPow m) := by
  have h := pic_map_translateSection_pow (Pic.ofIsInvertible L) x m hx
  rw [← pic_ofIsInvertible_tensorPow] at h
  obtain ⟨e⟩ := (Pic.eq_ofIsInvertible_iff _ (L.tensorPow m)).1 h
  exact ⟨((Scheme.Modules.pullback (translateSection x).left).mapIso
      (Pic.ofIsInvertibleIso (L.tensorPow m))).symm ≪≫
    (fromSkeletonToSkeletonIso _).symm ≪≫ e⟩

end
end Fpt.MilneConstant
