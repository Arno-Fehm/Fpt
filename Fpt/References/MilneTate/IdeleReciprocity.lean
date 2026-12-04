import Fpt.References.MilneTate.FunctionFieldPlaces
import Nyll.ClassFieldTheory.AlgebraicFunctionFieldTheory.Idele.OnePlaceDetermination
import Nyll.ClassFieldTheory.AlgebraicFunctionFieldTheory.Idele.PrincipalCore
import Mathlib.Topology.Algebra.InfiniteSum.Group

/-! The local symbols of an idele-class character satisfy the product
formula on principal elements. For a discrete character the product has
finite support. This form applies to characters of the quadratic Artin
map in function fields, including the fields of individual torsion points. -/
namespace Fpt.MilneTate
open FunctionField Filter
noncomputable section
variable {k K D : Type*} [Field k] [Field K] [Algebra k K]
  [AlgebraicCurve.HasPrincipalDivisors k K]
  [CommGroup D] [TopologicalSpace D] [IsTopologicalGroup D]

/-- Local component of an idele-class character. -/
def ideleClassSymbol (χ : IdeleClassGroup k K →ₜ* D) (v : AlgebraicCurve.Place k K)
    (x : Kˣ) : D :=
  χ (QuotientGroup.mk (IdeleGroup.placeIdele v (Units.map (algebraMap K v.adicCompletion) x)))

theorem hasProd_ideleClassSymbol (χ : IdeleClassGroup k K →ₜ* D) (x : Kˣ) :
    HasProd (fun v => ideleClassSymbol χ v x) 1 := by
  let q := QuotientGroup.mk' (IdeleGroup.principalSubgroup k K)
  let a := IdeleGroup.principalIdele k K x
  have ha : q a = 1 := (QuotientGroup.eq_one_iff _).mpr ⟨x,rfl⟩
  have h := (IdeleGroup.hasProd_placeIdele a).map (χ.toMonoidHom.comp q)
    (χ.continuous.comp QuotientGroup.continuous_mk)
  change HasProd (fun v => ideleClassSymbol χ v x) (χ (q a)) at h
  rwa [ha,map_one] at h

theorem finite_ideleClassSymbol_support [DiscreteTopology D]
    (χ : IdeleClassGroup k K →ₜ* D) (x : Kˣ) :
    (Function.mulSupport (fun v => ideleClassSymbol χ v x)).Finite := by
  have h := (hasProd_ideleClassSymbol χ x).multipliable.tendsto_cofinite_one
  exact eventually_cofinite.mp (h (IsOpen.mem_nhds (isOpen_discrete ({1} : Set D)) rfl))

/-- The product formula indexed by the places of the manuscript. -/
theorem hasProd_ideleClassSymbol_rational {k : Type} [Field k]
    [AlgebraicCurve.HasPrincipalDivisors k (RatFunc k)]
    (χ : IdeleClassGroup k (RatFunc k) →ₜ* D) (x : (RatFunc k)ˣ) :
    HasProd (fun p => ideleClassSymbol χ (curvePlace k p) x) 1 :=
  (curvePlaceEquiv k).hasProd_iff.mpr (hasProd_ideleClassSymbol χ x)

end
end Fpt.MilneTate
