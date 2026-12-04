import Fpt.References.MilneConstant.AmpleFinitePullback
import WeilConjectures.AlgebraicGeometry.AbelianVariety.Isogeny

/-! Degree of a quotient carrying a descended power of an ample line bundle. -/
namespace Fpt.MilneConstant
open CategoryTheory AlgebraicGeometry MonoidalCategory MonObj GrpObj
open Scheme.Modules
universe u
noncomputable section
variable {k : Type u} [Field k]
variable {A B : Over (Spec (.of k))} [GrpObj A] [GrpObj B]
variable [IsAbelianVariety A] [IsAbelianVariety B]

omit [GrpObj A] [IsAbelianVariety A] in
private theorem ample_congr {f : A.left ⟶ Spec (.of k)} {L N : A.left.Modules}
    (amp : AlgebraicGeometry.IsAmple f L) (e : L ≅ N) : AlgebraicGeometry.IsAmple f N := by
  obtain ⟨inv, m, hm, h⟩ := amp
  exact ⟨IsInvertible.of_iso e, m, hm, h.of_iso (tensorPowerIso e m)⟩

/-- Symmetrization commutes with pulling back a descended power along a group map. -/
def pullbackSymmetrisationPower (q : A ⟶ B) [IsMonHom q] (L : A.left.Modules)
    (M : B.left.Modules) (m : ℕ) (e : overPullback q M ≅ L.tensorPow m) :
    overPullback q M.symmetrisation ≅ L.symmetrisation.tensorPow m := by
  have inv : q.left ≫ ι[B].left = ι[A].left ≫ q.left :=
    congrArg Over.Hom.left (GrpObj.inv_hom q).symm
  let t : overPullback q (overPullback ι[B] M) ≅ (overPullback ι[A] L).tensorPow m :=
    (pullbackComp q.left ι[B].left).app M ≪≫ (pullbackCongr inv).app M ≪≫
      (pullbackComp ι[A].left q.left).symm.app M ≪≫ (pullback ι[A].left).mapIso e ≪≫
        (nonempty_pullback_tensorPow_iso ι[A].left L m).some
  exact (nonempty_pullback_tensorObj_iso q.left M (overPullback ι[B] M)).some ≪≫
    (e ⊗ᵢ t) ≪≫ (L.tensorPowTensorObjIso (overPullback ι[A] L) m).symm

/-- Given reverse isogenies with composite multiplication by a positive integer,
the symmetrization of a descended bundle is ample and has the indicated degree. -/
theorem descended_degree (q : A ⟶ B) (v : B ⟶ A) [IsIsogeny q] [IsIsogeny v]
    (r : ℕ) (hr : 0 < r) (hvq : v ≫ q = (𝟙 B)^r)
    (L : A.left.Modules) (amp : AlgebraicGeometry.IsAmple A.hom L)
    (M : B.left.Modules) [M.IsInvertible] (m : ℕ) (hm : 0 < m)
    (desc : overPullback q M ≅ L.tensorPow m) :
    AlgebraicGeometry.IsAmple B.hom M.symmetrisation ∧
      (isogenyDegree q : ℤ) * B.hom.degree M.symmetrisation =
        (m : ℤ) ^ IsAbelianVariety.dim A * A.hom.degree L.symmetrisation := by
  let N := M.symmetrisation
  have : N.IsInvertible := inferInstanceAs (Scheme.Modules.tensorObj M (overPullback ι[B] M)).IsInvertible
  have : IsFinite v.left := IsIsogeny.isFinite v
  have : IsFinite q.left := IsIsogeny.isFinite q
  have e := pullbackSymmetrisationPower q L M m desc
  have a := IsAbelianVariety.isAmple_symmetrisation A L amp
  have aq : AlgebraicGeometry.IsAmple A.hom (overPullback q N) :=
    ample_congr (A := A) (a.tensorPow hm) e.symm
  have av := ample_pullback_of_finite v.left A.hom _ aq
  rw [Over.w] at av
  obtain ⟨power⟩ := nonempty_iso_overPullback_npow_id B N
    (IsAbelianVariety.nonempty_iso_overPullback_inv_symmetrisation B M) r
  let iso : overPullback v (overPullback q N) ≅ N.tensorPow (r^2) :=
    (pullbackComp v.left q.left).app N ≪≫
      (pullbackCongr (congrArg Over.Hom.left hvq)).app N ≪≫ power
  have aN := isAmple_of_power N (pow_pos hr 2) (ample_congr (A := B) av iso)
  have : IsReduced A.left := GeometricallyReduced.isReduced_of_flat_of_isLocallyNoetherian A.hom
  have : IsReduced B.left := GeometricallyReduced.isReduced_of_flat_of_isLocallyNoetherian B.hom
  have : IsIntegral A.left := isIntegral_of_irreducibleSpace_of_isReduced _
  have : IsIntegral B.left := isIntegral_of_irreducibleSpace_of_isReduced _
  have deg := A.hom.degree_pullback B.hom q.left (Over.w q) N aN
  rw [A.hom.degree_congr e, A.hom.degree_tensorPow _ a, IsIsogeny.finrank_eq] at deg
  exact ⟨aN, deg.symm⟩

/-- The degree of any isogeny through which the indicated tensor power
descends is bounded by the degree of the symmetrized polarization upstairs. -/
theorem isogenyDegree_le_of_descended_power (q : A ⟶ B) (v : B ⟶ A)
    [IsIsogeny q] [IsIsogeny v] (r : ℕ) (hr : 0 < r) (hvq : v ≫ q = (𝟙 B)^r)
    (L : A.left.Modules) (amp : AlgebraicGeometry.IsAmple A.hom L)
    (M : B.left.Modules) [M.IsInvertible] (m : ℕ) (hm : 0 < m)
    (desc : overPullback q M ≅ L.tensorPow m) :
    isogenyDegree q ≤ m ^ IsAbelianVariety.dim A * (A.hom.degree L.symmetrisation).toNat := by
  obtain ⟨a, eq⟩ := descended_degree q v r hr hvq L amp M m hm desc
  have pos := B.hom.degree_pos_of_isAmple_of_nonempty _ a
  have le : (isogenyDegree q : ℤ) ≤ (m : ℤ) ^ IsAbelianVariety.dim A * A.hom.degree L.symmetrisation := by
    rw [← eq]
    exact le_mul_of_one_le_right (by positivity) (by omega)
  have posA := A.hom.degree_pos_of_isAmple_of_nonempty _ (IsAbelianVariety.isAmple_symmetrisation A L amp)
  have cast : ((A.hom.degree L.symmetrisation).toNat : ℤ) = A.hom.degree L.symmetrisation :=
    Int.toNat_of_nonneg posA.le
  rw [← cast] at le
  exact_mod_cast le

/-- In the half-dimensional case symmetrization gives a polarization on
the quotient of exactly the same degree as the fixed one upstairs. -/
theorem polarization_degree_eq_of_descended_power (q : A ⟶ B) (v : B ⟶ A)
    [IsIsogeny q] [IsIsogeny v] (r : ℕ) (hr : 0 < r) (hvq : v ≫ q = (𝟙 B)^r)
    (L : A.left.Modules) (amp : AlgebraicGeometry.IsAmple A.hom L)
    (M : B.left.Modules) [M.IsInvertible] (m : ℕ) (hm : 0 < m)
    (desc : overPullback q M ≅ L.tensorPow m) (deg : isogenyDegree q = m ^ IsAbelianVariety.dim A) :
    AlgebraicGeometry.IsAmple B.hom M.symmetrisation ∧
      B.hom.degree M.symmetrisation = A.hom.degree L.symmetrisation := by
  obtain ⟨a, eq⟩ := descended_degree q v r hr hvq L amp M m hm desc
  rw [deg, Nat.cast_pow] at eq
  exact ⟨a, mul_left_cancel₀ (by positivity) eq⟩

end
end Fpt.MilneConstant
