import Fpt.References.BrauerReciprocity.ScalarHThreeProcyclic
import Fpt.References.BrauerReciprocity.GeometricVanishing
import Nyll.ClassFieldTheory.AlgebraicFunctionFieldTheory.Fields.AbsoluteConstantDegree
import TauCeti.Topology.Algebra.ContinuousMonoidHom.QuotientKerEquiv

/-! Arithmetic Frobenius identifies the constant-field quotient with the profinite
integers, with kernel exactly the fixing subgroup for the geometric field. -/

open TauCeti TauCeti.ContCohomology FunctionField Fpt.PoonenStoll

namespace Fpt.BrauerReciprocity

/-- Descend simultaneous geometric vanishing through the actual arithmetic degree map. -/
theorem scalar_hThree_of_geometric_vanishing (k K : Type) [Field k] [Finite k] [Field K]
    [Algebra k K] [Algebra k (SeparableClosure K)] [IsScalarTower k K (SeparableClosure K)]
    (full : ∀ x : K, IsSeparable k x → x ∈ (algebraMap k K).range)
    (geo : let N := (geometricConstantExtension k K (SeparableClosure K)).fixingSubgroup
           Subsingleton (continuousCohomology 2 (ofDiscreteModule ℤ N (Brauer.Scalars K))) ∧
           Subsingleton (continuousCohomology 3 (ofDiscreteModule ℤ N (Brauer.Scalars K)))) :
    Subsingleton (continuousCohomology 3
      (ofDiscreteModule ℤ Gal(SeparableClosure K/K) (Brauer.Scalars K))) := by
  let Ω := SeparableClosure K
  let d := absoluteConstantDegree k K Ω
  let N := d.toMonoidHom.ker
  have hN : N = (geometricConstantExtension k K Ω).fixingSubgroup := absoluteConstantDegree_ker k K Ω
  let P (i : ℕ) (H : Subgroup Gal(Ω/K)) :=
    Subsingleton (continuousCohomology i (ofDiscreteModule ℤ H (Brauer.Scalars K)))
  have h2 : Subsingleton (continuousCohomology 2 (ofDiscreteModule ℤ N (Brauer.Scalars K))) :=
    (congrArg (P 2) hN).mpr geo.1
  have h3 : Subsingleton (continuousCohomology 3 (ofDiscreteModule ℤ N (Brauer.Scalars K))) :=
    (congrArg (P 3) hN).mpr geo.2
  exact hThree_of_procyclic_quotient N (d.quotientKerEquivOfSurjective
    (absoluteConstantDegree_surjective k K Ω full)) (d.isClosed_ker)

end Fpt.BrauerReciprocity
