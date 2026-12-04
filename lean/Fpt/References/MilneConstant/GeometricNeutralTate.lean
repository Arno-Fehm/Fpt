import Fpt.References.MilneConstant.NeutralComponentTate
import WeilConjectures.AlgebraicGeometry.AbelianVariety.GeometricPoints

/-! A geometric Tate tower of a finite-type commutative group factors at
every level through its ground-field neutral component. This follows by
passing the tower to the base change, taking the neutral component there,
and mapping it back by the projection. -/
namespace Fpt.MilneConstant.TateGraph
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj AddCommGroup
universe u
noncomputable section
set_option quotPrecheck false
variable {k K : Type u} [Field k] [Field K] [Algebra k K]
variable (G : Over (Spec (.of k))) [GrpObj G] [IsCommMonObj G] [LocallyOfFiniteType G.hom] [QuasiCompact G.hom]
local notation "g" => (Spec.map (CommRingCat.ofHom (algebraMap k K)))
local notation "G'" => (Over.pullback (g)).obj G

private theorem baseChangePoint_projection (x : Gp (K:=K) G) :
    ((Scheme.pointsAddEquivBaseChangePoints G (g) x).toMul.left) ≫ pullback.fst G.hom (g) = x.toMul.left := by
  change (Scheme.pullbackDiagonalSection (g) ≫ (Over.pullback (g)).map x.toMul).left ≫ _ = _
  rw [Scheme.pullbackDiagonalSection_comp_map_left, pullback.lift_fst]

/-- Every level of the original geometric tower lands in the open and closed
neutral subgroup over the original constant field. -/
theorem geometricTate_mem_identityComponent (t : tateModule 2 (Gp (K:=K) G)) (n : ℕ) :
    Set.range (t.1 n).toMul.left.base ⊆ connectedComponent (AlgebraicGeometry.GrpObj.onePoint G) := by
  rintro _ ⟨s,rfl⟩
  let e := Scheme.pointsAddEquivBaseChangePoints G (g)
  letI : IsCommMonObj (G') := Functor.isCommMonObj_obj (F:=Over.pullback (g))
  let a : tateModule 2 (Additive (𝟙_ (Over (Spec (.of K))) ⟶ G')) :=
    tateModule.map (ℓ:=2) e.toAddMonoidHom t
  let p := pullback.fst G.hom (g)
  have : LocallyOfFiniteType (G').hom := inferInstanceAs (LocallyOfFiniteType (pullback.snd G.hom (g)))
  have : QuasiCompact (G').hom := inferInstanceAs (QuasiCompact (pullback.snd G.hom (g)))
  have hc : Finite (ConnectedComponents (G').left) := by
    letI := AlgebraicGeometry.isNoetherian_left (G')
    exact TopologicalSpace.NoetherianSpace.finite_connectedComponents
  have ht := tatePoint_mem_neutral_component (G') a n s
  have h := p.continuous.mapsTo_connectedComponent ((η[G']).left s) ht
  have val (x : Gp (K:=K) G) : p ((e x).toMul.left s) = x.toMul.left s :=
    congrArg (fun f : Spec (.of K) ⟶ G.left => f s) (baseChangePoint_projection G x)
  have zero : p (η[G'].left s) = AlgebraicGeometry.GrpObj.onePoint G := by
    have z := val 0
    rw [map_zero] at z
    have h₀ : (1 : 𝟙_ (Over (Spec (.of K))) ⟶ G') = η[G'] := by rw [Hom.one_def,toUnit_unit,Category.id_comp]
    change p ((1 : 𝟙_ (Over (Spec (.of K))) ⟶ G').left s) = (1 : GPoint (k:=k) (K:=K) ⟶ G).left s at z
    rw [h₀,Hom.one_def] at z
    exact z.trans (congrArg (fun a => η[G].left a) (Subsingleton.elim (α:=PrimeSpectrum k) _ _))
  change p ((e (t.1 n)).toMul.left s) ∈ connectedComponent (p (η[G'].left s)) at h
  rwa [val,zero] at h

end
end Fpt.MilneConstant.TateGraph
