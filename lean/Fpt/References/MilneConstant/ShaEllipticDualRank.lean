import Fpt.References.MilneConstant.SupersingularTate
import Fpt.References.MilneConstant.ShaPicardCoordinates

/-! Recovering elliptic Tate coordinates from the integral dual torsion system. -/
namespace Fpt.MilneConstant.ShaTate
noncomputable section
open AddCommGroup Fpt.CharThree Fpt.EllipticGalois
attribute [local instance] Classical.decEq

variable {A B : Type*} [AddCommGroup A] [AddCommGroup B]
variable (divisible : ∀ (n : ℕ) (y : A), (2:ℤ)^n • y = 0 → ∃ z, (2:ℤ) • z = y)
variable (e : tateModule 2 A ≃ₗ[ℤ_[2]] (Fin 2 → ℤ_[2]))

/-- Two compatible systems of finite characters determined by a basis of the
elliptic Tate module. -/
def dualCoordinate (i : Fin 2) : torsionDualLimit 2 A :=
  (tateModule.torsionDualLimitAddEquiv divisible).symm ((LinearMap.proj i).comp e.toLinearMap)

/-- Evaluation of the finite characters agrees with the coordinate of the
original integral Tate point at every modulus. -/
theorem dualCoordinate_apply (i : Fin 2) (t : tateModule 2 A) (n : ℕ) :
    (dualCoordinate divisible e i).1 n (tateModule.coordTorsion t n) =
      PadicInt.toZModPow n (e t i) := by
  have h := tateModule.toZModPow_torsionDualLimitAddEquiv_apply divisible (dualCoordinate divisible e i) t n
  rw [dualCoordinate, AddEquiv.apply_symm_apply] at h
  exact h.symm

/-- Finite dual coordinates detect elliptic torsion. This is the integral
separation needed to recover an elliptic-valued monodromy map from two scalar
characters of the generic field. -/
theorem eq_of_dualCoordinate_eq (n : ℕ) (x y : JacobianTate.torsion A n)
    (eq : ∀ i, (dualCoordinate divisible e i).1 n x = (dualCoordinate divisible e i).1 n y) : x = y := by
  obtain ⟨t, rfl⟩ := tateModule.exists_coordTorsion_eq divisible n x
  obtain ⟨s, rfl⟩ := tateModule.exists_coordTorsion_eq divisible n y
  have equal (i : Fin 2) : PadicInt.toZModPow n (e t i) = PadicInt.toZModPow n (e s i) := by
    rw [← dualCoordinate_apply divisible e i t n, ← dualCoordinate_apply divisible e i s n]
    exact eq i
  have dv (i : Fin 2) : (2:ℤ_[2])^n ∣ (e t i - e s i) := by
    have ker := PadicInt.ker_toZModPow (p:=2) n
    rw [Nat.cast_ofNat] at ker
    rw [← Ideal.mem_span_singleton, ← ker, RingHom.mem_ker, map_sub, equal, sub_self]
  choose a ha using dv
  have factor : t - s = (2:ℤ_[2])^n • e.symm a := by
    apply e.injective
    funext i
    simpa [map_sub, map_smul] using ha i
  apply Subtype.ext
  apply sub_eq_zero.mp
  have hx := congrArg (fun q : tateModule 2 A => q.1 n) factor
  change t.1 n - s.1 n = _ at hx
  rw [show (2:ℤ_[2])^n = (((2:ℤ)^n:ℤ):ℤ_[2]) by push_cast; rfl, Int.cast_smul_eq_zsmul] at hx
  exact hx.trans (tateModule.pow_zsmul_coe (e.symm a) n)

/-- Assemble two linear forms on the Jacobian Tate module into an actual
elliptic-valued integral linear map with the prescribed two coordinates. -/
def assembleEllipticMap {V : Type*} [AddCommGroup V] [Module ℤ_[2] V]
    (forms : Fin 2 → V →ₗ[ℤ_[2]] ℤ_[2]) : V →ₗ[ℤ_[2]] tateModule 2 A :=
  e.symm.toLinearMap.comp (LinearMap.pi forms)

theorem assembleEllipticMap_coordinate {V : Type*} [AddCommGroup V] [Module ℤ_[2] V]
    (forms : Fin 2 → V →ₗ[ℤ_[2]] ℤ_[2]) (t : V) (i : Fin 2) :
    e (assembleEllipticMap e forms t) i = forms i t := by simp [assembleEllipticMap]

private theorem rank_two_with_decider {K : Type} [Field K] [CharP K 3] [IsSepClosed K]
    [d : DecidableEq K] :
    Nonempty (tateModule 2 (constantModel K).toAffine.Point ≃ₗ[ℤ_[2]] (Fin 2 → ℤ_[2])) := by
  have eq : d = Classical.decEq K := Subsingleton.elim _ _
  subst d
  exact Supersingular.rank_two (K:=K)

variable (D : Type) [Field D] [CharP D 3]
theorem constant_geometric_tate_rank_two :
    Nonempty (tateModule 2 (GeometricPoints (constantModel D)) ≃ₗ[ℤ_[2]] (Fin 2 → ℤ_[2])) := by
  let S := SeparableClosure D
  change Nonempty (tateModule 2 (((shortModel (1:D) 0).map (algebraMap D S)).toAffine.Point) ≃ₗ[ℤ_[2]] _)
  rw [shortModel_map, map_one, map_zero]
  exact rank_two_with_decider (K:=S)

end
end Fpt.MilneConstant.ShaTate
