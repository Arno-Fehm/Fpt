import Fpt.References.MilneConstant.FrobeniusEigenkernel
import Fpt.References.MilneConstant.PrimaryTate

/-! Any dyadic Tate map on which a power of Frobenius acts by the integer
r factors, integrally and uniquely, through the geometric points of the
scheme kernel of that Frobenius minus multiplication by r. -/
namespace Fpt.MilneConstant.TateGraph
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj AddCommGroup
universe u
noncomputable section
variable {k K : Type u} [Field k] [Finite k] [Field K] [Algebra k K]
variable (J : Over (Spec (.of k))) [GrpObj J] [IsAbelianVariety J]

abbrev eigenkernelPoints (d : ℕ) (r : ℤ) : AddSubgroup (Gp (K:=K) J) :=
  ((IsMonHom.monoidHom (frobeniusDifferenceHom J d r) (GPoint (k:=k) (K:=K))).toAdditive).ker

/-- This subgroup is represented by the kernel group scheme over the finite field. -/
def eigenkernelPointsEquiv (d : ℕ) (r : ℤ) :
    (GPoint (k:=k) (K:=K) ⟶ GrpObj.ker (frobeniusDifferenceHom J d r)) ≃
      eigenkernelPoints (K:=K) J d r :=
  (GrpObj.kerRepresentableBy (frobeniusDifferenceHom J d r)).homEquiv

theorem mem_eigenkernelPoints_iff (d : ℕ) (r : ℤ) (σ : K ≃ₐ[k] K)
    (power : ∀ a : K, σ a = a^(Nat.card k ^ d)) (x : Gp (K:=K) J) :
    x ∈ eigenkernelPoints (K:=K) J d r ↔ geometricBaseAut σ ≫ x.toMul = x.toMul^r := by
  change x.toMul ≫ (frobeniusEnd J d / (𝟙 J)^r) = 1 ↔ _
  rw [GrpObj.comp_div, GrpObj.comp_zpow, Category.comp_id, frobeniusEnd_point J d σ power x.toMul]
  exact div_eq_one

variable {V : Type*} [AddCommGroup V] [Module ℤ_[2] V]

/-- Passing to the scheme kernel loses no part of the integral eigenlattice. -/
theorem lift_to_frobenius_eigenkernel (d : ℕ) (r : ℤ) (σ : K ≃ₐ[k] K)
    (power : ∀ a : K, σ a = a^(Nat.card k ^ d)) (L : V →ₗ[ℤ_[2]] tateModule 2 (Gp (K:=K) J))
    (eigen : ∀ t n, geometricBaseAut σ ≫ ((L t).1 n).toMul = ((L t).1 n).toMul^r) :
    ∃! U : V →ₗ[ℤ_[2]] tateModule 2 (eigenkernelPoints (K:=K) J d r),
      (tateModule.map (eigenkernelPoints (K:=K) J d r).subtype).comp U = L := by
  let H := eigenkernelPoints (K:=K) J d r
  let lift (v : V) : tateModule 2 H :=
    ⟨fun n => ⟨(L v).1 n, (mem_eigenkernelPoints_iff J d r σ power _).mpr (eigen v n)⟩,
      fun n => Subtype.ext (tateModule.pow_zsmul_coe (L v) n),
      fun n => Subtype.ext (tateModule.zsmul_coe_succ (L v) n)⟩
  let U : V →ₗ[ℤ_[2]] tateModule 2 H :=
    { toFun := lift
      map_add' := fun x y => Subtype.ext (funext fun n => Subtype.ext (congrArg (fun z => z.1 n) (L.map_add x y)))
      map_smul' := fun c x => Subtype.ext (funext fun n => Subtype.ext (congrArg (fun z => z.1 n) (L.map_smul c x))) }
  refine ⟨U, LinearMap.ext (fun _ => rfl), ?_⟩
  intro u hu
  apply LinearMap.ext
  intro v
  apply Subtype.ext
  funext n
  exact Subtype.ext (congrArg (fun z : tateModule 2 (Gp (K:=K) J) => z.1 n) (DFunLike.congr_fun hu v))

theorem eigenkernel_detector {P : Prop} (d : ℕ) (r : ℤ) (σ : K ≃ₐ[k] K)
    (power : ∀ a : K, σ a = a^(Nat.card k ^ d)) (L : V →ₗ[ℤ_[2]] tateModule 2 (Gp (K:=K) J))
    (eigen : ∀ t n, geometricBaseAut σ ≫ ((L t).1 n).toMul = ((L t).1 n).toMul^r) (h : L=0 → P) :
    ∃ U : V →ₗ[ℤ_[2]] tateModule 2 (eigenkernelPoints (K:=K) J d r), U=0 → P := by
  obtain ⟨U,hu,_⟩ := lift_to_frobenius_eigenkernel J d r σ power L eigen
  refine ⟨U,fun z => h (hu.symm.trans ?_)⟩
  subst U
  exact LinearMap.comp_zero _

end
end Fpt.MilneConstant.TateGraph
