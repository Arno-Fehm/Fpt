import Fpt.References.BrauerReciprocity.TameFinitePlace
import Fpt.References.BrauerReciprocity.TameCoordinates
import Fpt.References.BrauerReciprocity.Resultant
import Fpt.References.BrauerReciprocity.TameNormCharacter

/-! At a finite prime, the polynomial uniformizer and the integral
angular unit recover each rational generator, and the residue norm
of its angular unit is the indicated resultant. -/

namespace Fpt.BrauerReciprocity
open Fpt.CompletedPlace Polynomial IsLocalRing
noncomputable section
attribute [local instance] Classical.decEq
variable {k : Type} [Field k]
local notation "O(" p ")" => integers (FieldAt (some (primePlace p)))

instance closedPoint_irreducible (p : ClosedPoint k) : Fact (Irreducible p.val) := ⟨p.property.1⟩

private theorem not_dvd (p q : ClosedPoint k) (h : p≠q) : ¬p.val ∣ q.val := by
  intro d
  have a := (Irreducible.dvd_irreducible_iff_associated p.property.1 q.property.1).mp d
  exact h (Subtype.ext (p.property.2.normalize_eq_self.symm.trans
    ((normalize_eq_normalize_iff.mpr ⟨a.dvd,a.symm.dvd⟩).trans q.property.2.normalize_eq_self)))

def finiteAngular (p : ClosedPoint k) : Generator k → O(p)ˣ
  | .inl a => Units.map ((integralMap (primePlace p)).comp C).toMonoidHom a
  | .inr q => if h : p=q then 1 else polynomialIntegralUnit p q.val (not_dvd p q h)

theorem finiteAngular_decomposition (p : ClosedPoint k) (g : Generator k) :
    Units.map (inclusion (some (primePlace p))).toMonoidHom (genUnit g) =
      Units.map (O(p).subtype.toMonoidHom) (finiteAngular p g) *
        (finiteUniformizer p)^generatorOrder (some p) g := by
  cases g with
  | inl a => simp [finiteAngular,generatorOrder]; rfl
  | inr q =>
    by_cases h : p=q
    · subst q; simp [finiteAngular,generatorOrder,genUnit,finiteUniformizer]
    · simp only [finiteAngular,dite_eq_right h,generatorOrder,if_neg h,zpow_zero,mul_one]
      apply Units.ext
      change polynomialMap (some (primePlace p)) q.val = (polynomialIntegralUnit p q.val (not_dvd p q h) : O(p)).val
      rw [polynomialIntegralUnit_val]
      rfl

def finiteResidueNorm (p : ClosedPoint k) : (ResidueField O(p))ˣ →* kˣ :=
  (Units.map (Algebra.norm k (S:=AdjoinRoot p.val))).comp (Units.map (primeResidueEquiv p).symm.toMonoidHom)

theorem finiteResidueNorm_angular [Finite k] (p : ClosedPoint k) (g : Generator k) :
    finiteResidueNorm p (Units.map (residue O(p)).toMonoidHom (finiteAngular p g)) = angularNorm (some p) g := by
  let : FiniteDimensional k (AdjoinRoot p.val) := (AdjoinRoot.powerBasis p.property.1.ne_zero).finite
  cases g with
  | inl a =>
    apply Units.ext
    change Algebra.norm k ((primeResidueEquiv p).symm (residue O(p) (integralMap (primePlace p) (C (a:k))))) = (a:k)^p.val.natDegree
    rw [← primeResidueEquiv_mk,RingEquiv.symm_apply_apply,AdjoinRoot.mk_C]
    change Algebra.norm k (algebraMap k (AdjoinRoot p.val) (a:k)) = (a:k)^p.val.natDegree
    rw [Algebra.norm_algebraMap]
    exact congrArg ((a:k)^·) finrank_quotient_span_eq_natDegree
  | inr q =>
    by_cases h : p=q
    · simp [finiteAngular,angularNorm,h]
    · simp only [finiteAngular,dite_eq_right h,angularNorm]
      apply Units.ext
      change Algebra.norm k ((primeResidueEquiv p).symm
        (Units.map (residue O(p)).toMonoidHom (polynomialIntegralUnit p q.val _) : ResidueField O(p))) =
        resultant p.val q.val
      rw [polynomialIntegralUnit_residue,RingEquiv.symm_apply_apply]
      exact norm_residue_eq_resultant _ _ p.property.2 (PerfectField.separable_of_irreducible p.property.1)

end
end Fpt.BrauerReciprocity
