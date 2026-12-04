import Fpt.References.MilneConstant.ShaWeilEllipticPicard
import Fpt.References.MilneConstant.ShaWeilTateCoordinates

/-! The two-adic span of actual pullbacks from an elliptic curve, and its
finite coefficients in the divided-divisor calculation. -/
namespace Fpt.MilneConstant.ShaTate
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.Scheme AddCommGroup
noncomputable section
attribute [local instance] Classical.decEq modelClassOver modelClassCurve modelClassSmooth modelClassProper modelClassNoetherian
variable {k : Type} [Field k] [IsAlgClosed k]
variable (W : WeierstrassCurve k) [W.IsElliptic]
variable (Y : AlgebraicCurve.CurveModel k W.toAffine.FunctionField)
variable (C : Scheme.{0}) [C.Over (Spec (.of k))]
local notation "E" => W.toAffine.Point
local notation "T" => tateModule 2
local notation "R" => ℤ_[2]

/-- Take a point of the elliptic curve to its divisor class and pull back
its line bundle along the specified morphism of curves. -/
def curvePullbackPoint (q : C ⟶ Y.C) : E →+ Additive C.Pic :=
  (Pic.mapHom q).toAdditive.comp
    ((picDegreeHom k Y.C).toAdditive.ker.subtype.comp (ellipticPointPicard W Y).toAddMonoidHom)

/-- Dominant morphisms defined over the geometric constant field. -/
def ellipticMaps := {q : C ⟶ Y.C // IsDominant q ∧ q.IsOver (Spec (.of k))}

def picardPullbackSpan : Submodule R (T (E) →ₗ[R] T (Additive C.Pic)) :=
  Submodule.span R (Set.range (fun q : ellipticMaps W Y C => tateModule.map (curvePullbackPoint W Y C q.val)))

/-- One finite list of maps and one list of integral two-adic coefficients
represent all torsion levels simultaneously. -/
theorem finite_pullbacks_of_mem (L : T (E) →ₗ[R] T (Additive C.Pic))
    (h : L ∈ picardPullbackSpan W Y C) :
    ∃ (m : ℕ) (q : Fin m → (C ⟶ Y.C)) (c : Fin m → R),
      (∀ i, IsDominant (q i)) ∧ (∀ i, (q i).IsOver (Spec (.of k))) ∧
      ∀ (u : T (E)) n, (L u).val n =
        ∑ i, (c i).appr n • (Pic.mapHom (q i)).toAdditive ((ellipticPointPicard W Y (u.val n)).val) := by
  let g (q : ellipticMaps W Y C) := tateModule.map (ℓ:=2) (curvePullbackPoint W Y C q.val)
  change L ∈ Submodule.span R (Set.range g) at h
  obtain ⟨c,hc⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp h
  let I := {q // q ∈ c.support}
  let e := Fintype.equivFin I
  refine ⟨_,fun i => (e.symm i).val.val,fun i => c (e.symm i).val,
    fun i => (e.symm i).val.property.1,fun i => (e.symm i).val.property.2,?_⟩
  intro u n
  let ev : (T (E) →ₗ[R] T (Additive C.Pic)) →+ Additive C.Pic :=
    AddMonoidHom.mk' (fun f => (f u).val n) (fun _ _ => rfl)
  have val := congrArg ev hc
  change ev (∑ q ∈ c.support, c q • g q) = (L u).val n at val
  rw [map_sum] at val
  rw [← val]
  let w (q : ellipticMaps W Y C) := (c q).appr n •
    (Pic.mapHom q.val).toAdditive ((ellipticPointPicard W Y (u.val n)).val)
  have coeff (q : ellipticMaps W Y C) : ev (c q • g q) = w q := natCast_zsmul _ _
  simp_rw [coeff]
  exact (Finset.sum_attach _ w).symm.trans ((e.symm.sum_comp (fun i : I => w i.val)).symm)

end
end Fpt.MilneConstant.ShaTate
