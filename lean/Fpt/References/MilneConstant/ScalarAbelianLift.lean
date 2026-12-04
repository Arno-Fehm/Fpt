import Fpt.References.MilneConstant.ScalarAbelianTate

/-! Factoring a Frobenius eigenmap into its abelian subvariety, with its
actual induced map on every geometric torsion coordinate. -/
namespace Fpt.MilneConstant.TateGraph
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj AddCommGroup
universe u
noncomputable section
variable {k K : Type u} [Field k] [Finite k] [Field K] [Algebra k K]
variable (J : Over (Spec (.of k))) [GrpObj J] [IsAbelianVariety J] (d : ℕ) (r : ℤ)
local notation "B" => scalarAbelianFactor J d r
local notation "S" => scalarSubgroup J d r

def scalarAbelianTateInclusion : tateModule 2 (Gp (K:=K) (B)) →ₗ[ℤ_[2]] tateModule 2 (Gp (K:=K) J) :=
  tateModule.map (IsMonHom.monoidHom (scalarAbelianInclusion J d r) (GPoint (k:=k) (K:=K))).toAdditive

theorem scalarAbelianTateEquiv_inclusion (t : tateModule 2 (Gp (K:=K) (B))) :
    tateModule.map (eigenkernelPoints (K:=K) J d r).subtype (scalarAbelianTateEquiv J d r t) =
      scalarAbelianTateInclusion J d r t := by
  apply Subtype.ext
  funext n
  apply Additive.toMul.injective
  change (((t.1 n).toMul ≫ AlgebraicGeometry.GrpObj.identityComponentι (S)) ≫ GrpObj.reducedι _) ≫ GrpObj.kerι _ =
    (t.1 n).toMul ≫ AlgebraicGeometry.GrpObj.identityComponentι (S) ≫ GrpObj.reducedι _ ≫ GrpObj.kerι _
  simp only [Category.assoc]

variable {V : Type*} [AddCommGroup V] [Module ℤ_[2] V]

theorem lift_to_scalar_abelian_factor (σ : K ≃ₐ[k] K)
    (power : ∀ a : K, σ a = a^(Nat.card k ^ d)) (L : V →ₗ[ℤ_[2]] tateModule 2 (Gp (K:=K) J))
    (eigen : ∀ t n, geometricBaseAut σ ≫ ((L t).1 n).toMul = ((L t).1 n).toMul^r) :
    ∃! U : V →ₗ[ℤ_[2]] tateModule 2 (Gp (K:=K) (B)),
      (scalarAbelianTateInclusion J d r).comp U = L := by
  obtain ⟨W,hw,unique⟩ := lift_to_frobenius_eigenkernel J d r σ power L eigen
  let e := scalarAbelianTateEquiv (K:=K) J d r
  let j := scalarAbelianTateInclusion (K:=K) J d r
  let inc := tateModule.map (ℓ:=2) (eigenkernelPoints (K:=K) J d r).subtype
  have act (x) : inc (e x) = j x := scalarAbelianTateEquiv_inclusion J d r x
  refine ⟨e.symm.toLinearMap.comp W,LinearMap.ext (fun v =>
    (act (e.symm (W v))).symm.trans ((congrArg inc (e.apply_symm_apply _)).trans (DFunLike.congr_fun hw v))),?_⟩
  intro U hu
  have he := unique (e.toLinearMap.comp U) (LinearMap.ext fun v => (act (U v)).trans (DFunLike.congr_fun hu v))
  exact LinearMap.ext fun v => e.injective ((DFunLike.congr_fun he v).trans (e.apply_symm_apply (W v)).symm)

end
end Fpt.MilneConstant.TateGraph
