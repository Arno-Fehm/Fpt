import Fpt.References.MilneConstant.LocalMaps
import Fpt.References.MilneConstant.ShaTorsionConstants

/-! Restriction of a compatible tower of Kummer cocycles to geometric monodromy. -/
namespace Fpt.MilneConstant.ShaTate
noncomputable section
open AddCommGroup Fpt.CharThree Fpt.EllipticGalois Fpt.Kummer
attribute [local instance] Classical.decEq

section Restriction
variable {G A : Type*} [Group G] [TopologicalSpace G] [AddCommGroup A] [TopologicalSpace A]
  [IsTopologicalAddGroup A] [DistribMulAction G A]
  (z : tateModule 2 (cocycles G A))

/-- Evaluating a tower of cocycles preserves its torsion and transition identities. -/
def evaluateTower (g : G) : tateModule 2 A :=
  tateModule.map ((Pi.evalAddMonoidHom (fun _ : G => A) g).comp (cocycles G A).subtype) z

@[simp] theorem evaluateTower_coord (g : G) (n : ℕ) :
    (evaluateTower z g).1 n = (z.1 n).1 g := rfl

variable (H : Subgroup G)
  (fixed : ∀ (h : H) (n : ℕ) (a : A), (2 : ℤ)^n • a = 0 → h.1 • a = a)

include fixed in
private theorem fixes_value (h : H) (g : G) (n : ℕ) :
    h.1 • (z.1 n).1 g = (z.1 n).1 g :=
  fixed h n _ (tateModule.pow_zsmul_coe (evaluateTower z g) n)

/-- On a group acting trivially on prime-power torsion, a cocycle tower is an ordinary
continuous homomorphism to the Tate module with its inverse-limit topology. -/
def restrictCharacter : H →ₜ* Multiplicative (tateModule 2 A) where
  toFun h := Multiplicative.ofAdd (evaluateTower z h.1)
  map_one' := by
    change evaluateTower z 1 = 0
    apply Subtype.ext
    funext n
    have e := (z.1 n).2.2 1 1
    simp only [one_mul, one_smul] at e
    exact (add_eq_left.mp e.symm)
  map_mul' h i := by
    change evaluateTower z (h.1 * i.1) = evaluateTower z h.1 + evaluateTower z i.1
    apply Subtype.ext
    funext n
    change (z.1 n).1 (h.1*i.1) = (z.1 n).1 h.1 + (z.1 n).1 i.1
    rw [(z.1 n).2.2, fixes_value z H fixed]
  continuous_toFun := by
    change Continuous (fun h : H => evaluateTower z h.1)
    apply Continuous.subtype_mk
    exact continuous_pi fun n => (z.1 n).2.1.comp continuous_subtype_val

/-- Arithmetic conjugation of the geometric character agrees with the action on the
elliptic torsion. The equation applies to any conjugate that lies in the same subgroup. -/
theorem restrictCharacter_conjugate (h h' : H) (g : G) (conj : h'.1 = g * h.1 * g⁻¹) (n : ℕ) :
    ((restrictCharacter z H fixed h').toAdd).1 n =
      g • ((restrictCharacter z H fixed h).toAdd).1 n := by
  change (z.1 n).1 h'.1 = g • (z.1 n).1 h.1
  have comm : h'.1 * g = g * h.1 := by rw [conj, mul_assoc (g * h.1), inv_mul_cancel, mul_one]
  have eq := congrArg (z.1 n).1 comm
  rw [(z.1 n).2.2, (z.1 n).2.2, fixes_value z H fixed] at eq
  exact add_right_cancel (eq.trans (add_comm _ _))

end Restriction

variable (k : Type) {E : Type} [Field k] [Field E] [Algebra k E] [CharP k 3] [CharP E 3]
  [Algebra k (SeparableClosure E)]

abbrev geometricSubgroup :=
  (FunctionField.geometricConstantExtension k E (SeparableClosure E)).fixingSubgroup

/-- The monodromy character on the geometric constant extension of the function field. -/
def geometricCharacter (z : tateModule 2 (cocycles (Galois E) (GeometricPoints (constantModel E)))) :
    geometricSubgroup k (E := E) →ₜ* Multiplicative (tateModule 2 (GeometricPoints (constantModel E))) := by
  letI : CharP (SeparableClosure E) 3 :=
    charP_of_injective_algebraMap (algebraMap E (SeparableClosure E)).injective 3
  exact restrictCharacter z _ (fun h n P tors =>
    geometricSubgroup_fixes_torsion k (E := E) (S := SeparableClosure E) h n P tors)

end
end Fpt.MilneConstant.ShaTate
