import Fpt.References.MilneConstant.EllipticGeometricTrace
import Fpt.References.MilneConstant.EllipticTateTrace
import Fpt.References.MilneConstant.ArithmeticTateProduct

/-! Rationality of the geometric Tate trace of every ground-field endomorphism. -/
namespace Fpt.MilneConstant.TateGraph
open CategoryTheory CategoryTheory.MonObj AlgebraicGeometry Fpt.CharThree Fpt.EllipticReduction ShaTate
open AddCommGroup
open scoped TensorProduct
noncomputable section
set_option quotPrecheck false
variable {k K : Type} [Field k] [CharP k 3] [Field K] [CharP K 3] [Algebra k K] [IsSepClosed K]
local notation "E₀" => Over.mk (constantModel k).projModelOver
local notation "R" => ℤ_[2]
local notation "Q" => ℚ_[2]
local notation "S" => T (Gp (K := K) (E₀))
attribute [local instance] Classical.decEq
private local instance ellipticGroundTraceCurve : (constantModel k).IsElliptic := shortModel_elliptic one_ne_zero
private local instance ellipticGroundTraceAbelian : IsAbelianVariety E₀ := constantProjectiveIsAbelian

theorem rational_trace_actual_constant_elliptic (f : E₀ ⟶ E₀) [IsMonHom f] :
    ∃ r : ℚ, algebraMap ℚ Q r = LinearMap.trace Q (Q ⊗[R] S)
      (rationalGeometricPointMap (K := K) f) := by
  apply trace_constantProjectiveEnd_rational (k := k) (K := K) f
  intro g hg
  obtain ⟨b,hb⟩ := exists_hom_eq_projectiveEndOnAffine (constantModel K) g
  exact ⟨ellipticCompositionTrace b, hb ▸ trace_constant_elliptic_tate b⟩

/-- In particular, the elliptic factor gives a nonzero finite-dimensional
dyadic space in mixed graph recovery. -/
theorem constant_elliptic_rational_basis :
    Nonempty (Module.Basis (Fin 2) Q (Q ⊗[R] S)) := by
  let e := tateModule.congr (ℓ := 2) (constantProjectiveGeoPoints (l := k) (K := K))
  obtain ⟨b⟩ := Supersingular.rank_two (K := K)
  let c := (Pi.basisFun R (Fin 2)).map (b.symm.trans e)
  exact ⟨c.baseChange Q⟩

end
end Fpt.MilneConstant.TateGraph
