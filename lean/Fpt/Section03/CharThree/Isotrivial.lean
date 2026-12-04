import Mathlib.AlgebraicGeometry.EllipticCurve.VariableChange
import Mathlib.FieldTheory.IsSepClosed
import Mathlib.FieldTheory.Galois.GaloisClosure
import Mathlib.Tactic

/-! The reciprocal quartic and its Weierstrass model in characteristic three.
The admissible coordinate change is defined over a finite Galois extension,
including for every quadratic twist. -/
namespace Fpt.CharThree
noncomputable section

variable {K : Type} [Field K]

def quarticToU (z v : K) := 2*(v+z^2)+z
def quarticToV (z v : K) := ((4*quarticToU z v-1)*z+quarticToU z v)/2
def cubicToZ (u v : K) := (2*v-u)/(4*u-1)
def cubicToV (u v : K) := (u-2*(cubicToZ u v)^2-cubicToZ u v)/2

/-- The quartic-to-cubic change of affine coordinates. -/
theorem quartic_to_cubic {a z v : K} (h2 : (2:K)≠0) (h : v^2=z^4+z^3+a) :
    quarticToV z v ^ 2 = quarticToU z v ^ 3-4*a*quarticToU z v+a := by
  unfold quarticToV quarticToU
  field_simp
  linear_combination -(8*v+8*z^2+4*z-1)*(4:K)*h

theorem cubic_quartic_left_inverse {z v : K} (h2 : (2:K)≠0) (h : 4*quarticToU z v-1≠0) :
    cubicToZ (quarticToU z v) (quarticToV z v)=z ∧ cubicToV (quarticToU z v) (quarticToV z v)=v := by
  have hz : cubicToZ (quarticToU z v) (quarticToV z v)=z := by
    unfold cubicToZ quarticToV
    field_simp
    ring
  refine ⟨hz,?_⟩
  rw [cubicToV,hz,quarticToU]
  field_simp
  ring

theorem cubic_quartic_right_inverse {u v : K} (h2 : (2:K)≠0) (h : 4*u-1≠0) :
    quarticToU (cubicToZ u v) (cubicToV u v)=u ∧ quarticToV (cubicToZ u v) (cubicToV u v)=v := by
  have hu : quarticToU (cubicToZ u v) (cubicToV u v)=u := by
    unfold quarticToU cubicToV
    field_simp
    ring
  refine ⟨hu,?_⟩
  rw [quarticToV,hu,cubicToZ]
  field_simp
  ring

/-- On the open chart 4U−1≠0 the inverse sends points of the cubic
back to the quartic. -/
theorem cubic_to_quartic {a u v : K} (h2 : (2:K)≠0) (hU : 4*u-1≠0)
    (h : v^2=u^3-4*a*u+a) : cubicToV u v ^ 2 = cubicToZ u v ^ 4+cubicToZ u v ^ 3+a := by
  have he (z t : K) : quarticToV z t^2-(quarticToU z t^3-4*a*quarticToU z t+a) =
      -(4*quarticToU z t-1)*(t^2-(z^4+z^3+a)) := by
    unfold quarticToV quarticToU
    field_simp
    ring
  have hh := he (cubicToZ u v) (cubicToV u v)
  obtain ⟨hu,hv⟩ := cubic_quartic_right_inverse h2 hU (v := v)
  rw [hu,hv,h,sub_self] at hh
  exact sub_eq_zero.mp ((mul_eq_zero.mp hh.symm).resolve_left (neg_ne_zero.mpr hU))

/-- The Jacobian equation of the reciprocal quartic has `b=a`. Allowing an
arbitrary constant term gives the same construction for all quadratic twists. -/
def shortModel (a b : K) : WeierstrassCurve K := ⟨0,0,0,-a,b⟩
def constantModel (K : Type) [Field K] : WeierstrassCurve K := shortModel 1 0

theorem shortModel_map {L : Type} [Field L] (f : K →+* L) (a b : K) :
    (shortModel a b).map f = shortModel (f a) (f b) := by
  apply WeierstrassCurve.ext <;> simp [shortModel,WeierstrassCurve.map]

variable [CharP K 3]

theorem shortModel_discriminant (a b : K) : (shortModel a b).Δ=a^3 := by
  unfold WeierstrassCurve.Δ WeierstrassCurve.b₂ WeierstrassCurve.b₄ WeierstrassCurve.b₆ WeierstrassCurve.b₈ shortModel
  linear_combination (21*a^3-144*b^2) * (CharP.cast_eq_zero K 3)

theorem shortModel_elliptic {a b : K} (ha : a≠0) : (shortModel a b).IsElliptic :=
  ⟨(shortModel_discriminant a b) ▸ (pow_ne_zero 3 ha).isUnit⟩

theorem shortModel_j (a b : K) [(shortModel a b).IsElliptic] : (shortModel a b).j=0 := by
  apply WeierstrassCurve.j_eq_zero
  unfold WeierstrassCurve.c₄ WeierstrassCurve.b₂ WeierstrassCurve.b₄ shortModel
  linear_combination 16*a*(CharP.cast_eq_zero K 3)

theorem shortModel_isomorphism {a b e d : K} (ha : a≠0) (he : e^3-a*e+b=0) (hd : d^4=a) :
    ∃ C : WeierstrassCurve.VariableChange K, C • shortModel a b=constantModel K := by
  have hd' : d≠0 := by rintro rfl; simp_all
  let C : WeierstrassCurve.VariableChange K := ⟨Units.mk0 d hd',e,0,0⟩
  refine ⟨C,?_⟩
  have h3 : (3:K)=0 := CharP.cast_eq_zero K 3
  rw [WeierstrassCurve.variableChange_def]
  ext <;> simp [C,shortModel,constantModel,h3]
  · rw [← hd]
    field_simp
  · right
    linear_combination he

/-- The shift and scale that trivialize the short model are defined
together over a finite Galois extension. -/
theorem finite_galois_trivializing_coordinates (a b : K) (ha : a≠0) :
    ∃ L : FiniteGaloisIntermediateField K (SeparableClosure K),
      ∃ e d : L, e^3-algebraMap K L a*e+algebraMap K L b=0 ∧ d^4=algebraMap K L a := by
  let S := SeparableClosure K
  let a' := algebraMap K S a
  let b' := algebraMap K S b
  have ha' : a'≠0 := by simpa [a'] using (algebraMap K S).injective.ne ha
  obtain ⟨e,he⟩ := IsSepClosed.exists_root_C_mul_X_pow_add_C_mul_X_add_C' 3 3 (1:S) (-a') b'
    (dvd_refl 3) (by decide) (neg_ne_zero.mpr ha')
  let : NeZero (4:S) := ⟨by rw [show (4:S)=1 by linear_combination (CharP.cast_eq_zero S 3)]; exact one_ne_zero⟩
  obtain ⟨d,hd⟩ := IsSepClosed.exists_pow_nat_eq a' 4
  let L := FiniteGaloisIntermediateField.adjoin K ({e,d} : Set S)
  let e' : L := ⟨e,FiniteGaloisIntermediateField.subset_adjoin K _ (by simp)⟩
  let d' : L := ⟨d,FiniteGaloisIntermediateField.subset_adjoin K _ (by simp)⟩
  have he' : e'^3-algebraMap K L a*e'+algebraMap K L b=0 := by
    apply L.toIntermediateField.subtype.injective
    change e^3-a'*e+b'=0
    linear_combination he
  have hd' : d'^4=algebraMap K L a := by
    apply L.toIntermediateField.subtype.injective
    exact hd
  exact ⟨L,e',d',he',hd'⟩

/-- Finite Galois trivialization over a genuine intermediate field of the
separable closure. The target is the constant elliptic curve Y²=X³−X. -/
theorem finite_galois_constant_model (a b : K) (ha : a≠0) :
    ∃ L : FiniteGaloisIntermediateField K (SeparableClosure K),
      ∃ C : WeierstrassCurve.VariableChange L, C • (shortModel a b).map (algebraMap K L)=constantModel L := by
  obtain ⟨L,e,d,he',hd'⟩ := finite_galois_trivializing_coordinates a b ha
  obtain ⟨C,hC⟩ := shortModel_isomorphism (by simpa using (algebraMap K L).injective.ne ha) he' hd'
  exact ⟨L,C,by rw [shortModel_map]; exact hC⟩

/-- The twist by t of Y²=X³−aX+a has short Weierstrass coefficients
−t²a and t³a. Every such twist acquires the same constant model. -/
theorem quartic_twist_isotrivial {a t : K} (ha : a≠0) (ht : t≠0) :
    ∃ L : FiniteGaloisIntermediateField K (SeparableClosure K), ∃ C : WeierstrassCurve.VariableChange L,
      C • (shortModel (t^2*a) (t^3*a)).map (algebraMap K L)=constantModel L :=
  finite_galois_constant_model _ _ (mul_ne_zero (pow_ne_zero _ ht) ha)

end
end Fpt.CharThree
