import Fpt.References.MilneConstant.GeometricLevelPresentation
import Fpt.References.MilneConstant.ScalarTatePairing
import Fpt.References.MilneConstant.TateThetaLevelIsotropy
import Fpt.References.MilneConstant.TateThetaQuotientDescent
import Fpt.References.MilneConstant.TateDescendedDegree
import Fpt.References.MilneConstant.TatePolarizedQuotientDegree

/-! Nondegeneracy of the geometric theta form by degree growth on isotropic quotients. -/
namespace Fpt.MilneConstant.TateGraph
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open MonoidalCategory CartesianMonoidalCategory MonObj AddCommGroup
open TatePolarizedLattice Scheme.Modules
open scoped TensorProduct
universe u
noncomputable section
set_option quotPrecheck false
variable {k : Type u} [Field k] [CharP k 3] [IsAlgClosed k]
variable (A : Over (Spec (.of k))) [GrpObj A] [IsAbelianVariety A]
variable (L : A.left.Modules) [L.IsInvertible] (hsymm : Nonempty (overPullback ι[A] L ≅ L))
local notation "R" => ℤ_[2]
local notation "Q" => ℚ_[2]
local notation "G" => Gp (K := k) A
local notation "V" => Q ⊗[R] T G

def selfThetaIntegral : T G →ₗ[R] T G →ₗ[R] tateModule 2 (Additive kˣ) :=
  let e := (tateModule.congr (ℓ := 2) (geometricSelfSections A)).toLinearMap
  (thetaTatePairing A L hsymm).compl₁₂ e e

set_option maxHeartbeats 1000000 in
/-- The theta form of a symmetric ample bundle over an algebraically closed
field of characteristic three is nondegenerate on the rational two-adic Tate module. -/
theorem selfThetaForm_nondegenerate (amp : AlgebraicGeometry.IsAmple A.hom L) :
    (scalarTateForm (selfThetaIntegral A L hsymm)).Nondegenerate := by
  let b := selfThetaIntegral A L hsymm
  obtain ⟨basis⟩ := geometric_tate_basis (K := k) A
  have : Module.Finite R (T G) := Module.Finite.equiv basis.symm
  have : Module.Free R (T G) := Module.Free.of_equiv basis.symm
  have rk : Module.finrank R (T G) = 2 * IsAbelianVariety.dim A := by simpa using basis.finrank_eq
  apply nondegenerate_of_isotropic_degree_bound (scalarTateForm b)
    (scalarTateForm_isAlt b (fun t => thetaTatePairing_self A L hsymm _))
    (IsAbelianVariety.dim A) (A.hom.degree L.symmetrisation).toNat (Module.finrank_baseChange.trans rk)
  intro W iso n
  obtain ⟨B,hg,hab,q,v,hq,hv,hqv,hvq,hker,_,H,hH,i,fin,mon,mono,kills,ker,image⟩ :=
    exists_levelImage_quotient_presented A W (stable_over_geometric_field A W) n
  have : IsFinite q.left := IsIsogeny.isFinite q
  have : Flat q.left := IsIsogeny.flat q
  let e := tateModule.congr (ℓ := 2) (geometricSelfSections A)
  let S := e '' (integralLattice W : Set (T G))
  obtain ⟨ht,hi⟩ := thetaPairing_trivial_of_tateLifts A L hsymm (kernelPointMap i).range n S
    (by
      intro x
      obtain ⟨t,ht,he⟩ := (mem_levelImage W n _).1
        ((kernelPointRange_iff_levelImage A i W n image x.val).1 x.property)
      refine ⟨e t, ⟨t,ht,rfl⟩, ?_⟩
      exact congrArg Additive.toMul ((congrArg (geometricSelfSections A) he).trans
        ((geometricSelfSections A).apply_symm_apply _)))
    (by
      rintro _ ⟨s,hs,rfl⟩ _ ⟨t,ht,rfl⟩
      exact integral_pairing_eq_zero_of_scalar_isotropy b W iso hs ht)
  obtain ⟨M,inv,⟨desc⟩⟩ := exists_lineBundle_of_thetaIsotropic i ker L (2^n) ht hi
  have bound := isogenyDegree_le_of_descended_power q v _ (by positivity) hvq L amp M
    (2^n) (by positivity) desc
  rwa [levelImage_isogeny_degree A W n q v hqv hker, card_levelImage, ← pow_mul] at bound

end
end Fpt.MilneConstant.TateGraph
