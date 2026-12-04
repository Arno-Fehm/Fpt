import Fpt.References.MilneConstant.ScalarSubgroupTate
import Fpt.References.MilneConstant.GeometricNeutralTate

/-! The integral Tate module of the Frobenius kernel is the Tate module
of its scalar abelian subvariety, including when the scheme kernel has
nontrivial nilpotents or a nontrivial component group. -/
namespace Fpt.MilneConstant.TateGraph
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj AddCommGroup
universe u
noncomputable section

private theorem bijective_tate_inclusion {A B : Type*} [AddCommGroup A] [AddCommGroup B]
    (j : A →+ B) (inj : Function.Injective j)
    (lift : ∀ t : tateModule 2 B, ∀ n, t.1 n ∈ Set.range j) :
    Function.Bijective (tateModule.map (ℓ:=2) j) := by
  constructor
  · intro x y eq
    exact Subtype.ext (funext fun n => inj (congrArg (fun z : tateModule 2 B => z.1 n) eq))
  · intro t
    choose z hz using lift t
    refine ⟨⟨z,fun n => inj ?_,fun n => inj ?_⟩,Subtype.ext (funext hz)⟩
    · rw [map_zsmul,map_zero,hz,tateModule.pow_zsmul_coe]
    · rw [map_zsmul,hz,hz,tateModule.zsmul_coe_succ]

variable {k K : Type u} [Field k] [Field K] [Algebra k K]
variable (G : Over (Spec (.of k))) [GrpObj G] [IsCommMonObj G] [LocallyOfFiniteType G.hom] [QuasiCompact G.hom]

/-- The neutral-component inclusion induces an isomorphism on the entire
geometric dyadic Tate module, over any field extension. -/
def neutralTateEquiv [IsCommMonObj (AlgebraicGeometry.GrpObj.identityComponent G)] :
    tateModule 2 (Gp (K:=K) (AlgebraicGeometry.GrpObj.identityComponent G)) ≃ₗ[ℤ_[2]]
      tateModule 2 (Gp (K:=K) G) := by
  let i := AlgebraicGeometry.GrpObj.identityComponentι G
  let j := (IsMonHom.monoidHom i (GPoint (k:=k) (K:=K))).toAdditive
  apply LinearEquiv.ofBijective (tateModule.map j)
  apply bijective_tate_inclusion j (fun a b eq => Additive.toMul.injective ((cancel_mono i).mp eq))
  intro t n
  let x := (t.1 n).toMul
  let hx := geometricTate_mem_identityComponent G t n
  exact ⟨Additive.ofMul (AlgebraicGeometry.GrpObj.identityComponentLift G x hx),
    congrArg Additive.ofMul (AlgebraicGeometry.GrpObj.identityComponentLift_comp_identityComponentι G x hx)⟩

variable [Finite k] (J : Over (Spec (.of k))) [GrpObj J] [IsAbelianVariety J] (d : ℕ) (r : ℤ)
local notation "S" => scalarSubgroup J d r
local instance : IsProper (S).hom := (scalarSubgroup_smooth_proper J d r).2

/-- Only the abelian subvariety with scalar Frobenius contributes to the
integral eigenlattice of the original arbitrary-genus Jacobian. -/
def scalarAbelianTateEquiv :
    tateModule 2 (Gp (K:=K) (scalarAbelianFactor J d r)) ≃ₗ[ℤ_[2]]
      tateModule 2 (eigenkernelPoints (K:=K) J d r) :=
  (neutralTateEquiv (K:=K) (S)).trans
    (tateModule.congr (ℓ:=2) (scalarSubgroupPointsAddEquiv (K:=K) J d r))

end
end Fpt.MilneConstant.TateGraph
