import Fpt.Section03.General.EllipticGalois
import Mathlib.GroupTheory.FreeAbelianGroup

/-! The divisor lift in Poonen–Stoll, Theorem 5, for an elliptic curve.
After a separable point trivializes a torsor represented by a cocycle `a`,
Galois acts on its geometric points by `P ↦ a σ + σ • P`. On this torsor the
difference of the translates of a point divisor is a degree-zero cocycle.
Taking its Abel sum recovers the original point-valued cocycle. -/

namespace Fpt.PoonenStoll.Divisor
noncomputable section

open Fpt.Kummer

variable {Γ A : Type*} [Group Γ] [TopologicalSpace Γ]
  [AddCommGroup A] [TopologicalSpace A] [IsTopologicalAddGroup A]
  [DistribMulAction Γ A]
  (a : cocycles Γ A)

/-- Divisors supported on the rational points over the chosen extension.
Over an imperfect separably closed field there can also be nonrational closed points. -/
def Divisors (_a : cocycles Γ A) := FreeAbelianGroup A

instance : AddCommGroup (Divisors a) := inferInstanceAs (AddCommGroup (FreeAbelianGroup A))
instance : TopologicalSpace (Divisors a) := ⊥
instance : DiscreteTopology (Divisors a) := ⟨rfl⟩

/-- The divisor consisting of a single geometric point with coefficient one. -/
def point (P : A) : Divisors a := FreeAbelianGroup.of P

@[elab_as_elim] private theorem divisor_induction {motive : Divisors a → Prop} (D : Divisors a)
    (zero : motive 0) (of : ∀ P, motive (point a P))
    (neg : ∀ P, motive (point a P) → motive (-point a P))
    (add : ∀ D E, motive D → motive E → motive (D + E)) : motive D :=
  FreeAbelianGroup.induction_on D zero of neg add

/-- The degree of a geometric divisor is its sum of coefficients. -/
def degree : Divisors a →+ ℤ := FreeAbelianGroup.lift fun _ => 1

/-- The sum of the geometric points using the elliptic group law and multiplicities. -/
def abelSum : Divisors a →+ A := FreeAbelianGroup.lift id

@[simp] theorem degree_point (P : A) : degree a (point a P) = 1 :=
  FreeAbelianGroup.lift_apply_of _ _

@[simp] theorem abelSum_point (P : A) : abelSum a (point a P) = P :=
  FreeAbelianGroup.lift_apply_of _ _

private theorem cocycle_one : a.val 1 = 0 := by
  have h := a.property.2 1 1
  simpa using h

/-- Transport a geometric divisor under the twisted action on its support. -/
def transport (σ : Γ) : Divisors a →+ Divisors a :=
  FreeAbelianGroup.map (fun P => a.val σ + σ • P)

@[simp] theorem transport_point (σ : Γ) (P : A) :
    transport a σ (point a P) = point a (a.val σ + σ • P) :=
  FreeAbelianGroup.map_of_apply _

instance : DistribMulAction Γ (Divisors a) where
  smul := fun σ D => transport a σ D
  one_smul D := by
    have h : (fun P : A => a.val 1 + (1 : Γ) • P) = id := funext fun _ => by simp [cocycle_one]
    exact (congrArg (fun f : A → A => FreeAbelianGroup.map f D) h).trans (FreeAbelianGroup.map_id_apply D)
  mul_smul σ τ D := by
    have h : (fun P : A => a.val (σ*τ) + (σ*τ) • P) =
        (fun P => a.val σ + σ • P) ∘ (fun P => a.val τ + τ • P) := by
      funext P
      simp [a.property.2, mul_smul, smul_add, add_assoc]
    exact (congrArg (fun f : A → A => FreeAbelianGroup.map f D) h).trans (FreeAbelianGroup.map_comp_apply D)
  smul_zero σ := (transport a σ).map_zero
  smul_add σ := (transport a σ).map_add

@[simp] theorem smul_point (σ : Γ) (P : A) :
    σ • point a P = point a (a.val σ + σ • P) := transport_point a σ P

@[simp] theorem degree_smul (σ : Γ) (D : Divisors a) : degree a (σ • D) = degree a D := by
  have h : (degree a).comp (transport a σ) = degree a :=
    FreeAbelianGroup.lift_ext _ _ fun P => by
      change degree a (transport a σ (point a P)) = degree a (point a P)
      simp
  exact DFunLike.congr_fun h D

/-- Translation by the cocycle contributes degree times the translation to the Abel sum. -/
theorem abelSum_smul (σ : Γ) (D : Divisors a) :
    abelSum a (σ • D) = degree a D • a.val σ + σ • abelSum a D := by
  induction D using divisor_induction a with
  | zero => simp
  | of P => simp
  | neg P ih =>
    simp only [smul_neg, map_neg, neg_zsmul]
    rw [ih, neg_add]
  | add D E hD hE =>
    simp only [smul_add, map_add, add_zsmul]
    rw [hD, hE]
    abel

/-- Geometric divisors of degree zero on the twisted torsor. -/
def degreeZero : AddSubgroup (Divisors a) := (degree a).ker

instance : DistribMulAction Γ (degreeZero a) where
  smul σ D := ⟨σ • D.val, (degree_smul a σ D.val).trans D.property⟩
  one_smul D := Subtype.ext (one_smul Γ D.val)
  mul_smul σ τ D := Subtype.ext (mul_smul σ τ D.val)
  smul_zero σ := Subtype.ext (smul_zero σ)
  smul_add σ x y := Subtype.ext (smul_add σ x.val y.val)

@[simp] theorem coe_smul_degreeZero (σ : Γ) (D : degreeZero a) :
    (σ • D).val = σ • D.val := rfl

@[simp] theorem abelSum_smul_degreeZero (σ : Γ) (D : degreeZero a) :
    abelSum a (σ • D).val = σ • abelSum a D.val := by
  rw [coe_smul_degreeZero, abelSum_smul, show degree a D.val = 0 from D.property]
  simp

/-- The Abel sum on degree-zero divisors is independent of the chosen origin of the torsor. -/
def abelMap : degreeZero a →+ A := (abelSum a).comp (degreeZero a).subtype

theorem abelMap_equivariant (σ : Γ) (D : degreeZero a) :
    abelMap a (σ • D) = σ • abelMap a D := abelSum_smul_degreeZero a σ D

theorem abelMap_surjective : Function.Surjective (abelMap a) := by
  intro P
  refine ⟨⟨point a P - point a 0, ?_⟩, ?_⟩
  · change degree a (point a P - point a 0) = 0
    simp
  · change abelSum a (point a P - point a 0) = P
    simp

variable [DiscreteTopology A] [ContinuousSMul Γ A]

instance : ContinuousSMul Γ (Divisors a) where
  continuous_smul := by
    rw [continuous_prod_of_discrete_right]
    intro D
    induction D using divisor_induction a with
    | zero => simpa only [smul_zero] using (continuous_const : Continuous fun _ : Γ => (0 : Divisors a))
    | of P =>
      change Continuous (fun σ : Γ => σ • point a P)
      simp only [smul_point]
      exact (continuous_of_discreteTopology : Continuous (point a)).comp
        (a.property.1.add (continuous_id.smul continuous_const))
    | neg P ih => simpa only [smul_neg, Pi.neg_def] using ih.neg
    | add D E hD hE => simpa only [smul_add, Pi.add_def] using hD.add hE

instance : ContinuousSMul Γ (degreeZero a) where
  continuous_smul := by
    apply Continuous.subtype_mk
    exact continuous_fst.smul (continuous_subtype_val.comp continuous_snd)

/-- On the twisted torsor, `σ[0] − [0]` is a continuous degree-zero divisor cocycle. -/
def lift : cocycles Γ (degreeZero a) := by
  let Z := coboundary Γ (Divisors a) (point a 0)
  have hZ (σ : Γ) : Z.val σ ∈ degreeZero a := by
    change degree a (σ • point a 0 - point a 0) = 0
    simp
  exact ⟨fun σ => ⟨Z.val σ, hZ σ⟩, Z.property.1.subtype_mk hZ,
    fun σ τ => Subtype.ext (Z.property.2 σ τ)⟩

theorem lift_is_coboundary (σ : Γ) :
    ((lift a).val σ).val = (coboundary Γ (Divisors a) (point a 0)).val σ := rfl

theorem lift_apply (σ : Γ) : ((lift a).val σ).val = point a (a.val σ) - point a 0 := by
  change σ • point a 0 - point a 0 = _
  simp

@[simp] theorem abelSum_lift (σ : Γ) : abelSum a ((lift a).val σ).val = a.val σ := by
  simp [lift_apply]

@[simp] theorem abelMap_lift (σ : Γ) : abelMap a ((lift a).val σ) = a.val σ :=
  abelSum_lift a σ

end
end Fpt.PoonenStoll.Divisor
