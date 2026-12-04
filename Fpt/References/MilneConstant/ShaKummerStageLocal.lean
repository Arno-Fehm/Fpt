import Fpt.References.MilneConstant.ShaLocalMapMonodromy
import Fpt.References.MilneConstant.LocalSquare

/-! Orders of functions over finite constant stages, using local solubility over the
original field. Scalar Kummer functions and cocycles need not have the same field of definition. -/
namespace Fpt.MilneConstant.ShaTate
noncomputable section
open Fpt.CharThree Fpt.EllipticGalois Fpt.Kummer FunctionField ValuativeRel TauCeti
attribute [local instance] Classical.decEq
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 150000

variable {k D K : Type} [Field k] [CharP k 3] [Finite k] [Field D] [Field K]
  [Algebra k (SeparableClosure D)] [Algebra k (SeparableClosure K)]

omit [Finite k] [Algebra k (SeparableClosure D)] in
private theorem value_zero_of_local_map [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K] [CharP K 3]
    (W : WeierstrassCurve D) {V : WeierstrassCurve K} (hv : V = constantModel K)
    (f : LocalMap W V) (z : cocycles (Galois D) (GeometricPoints W))
    (n : ℕ) (tz : (2:ℕ)^n • z = 0)
    (zero : f.cochains.hOne (QuotientAddGroup.mk' (geometricCoboundary W).range z) = 0)
    (σ : (geometricConstantExtension k K (SeparableClosure K)).fixingSubgroup) : z.1 (f.res σ.1) = 0 := by
  subst V
  have hb : f.cochains.cocycles z ∈ (geometricCoboundary (constantModel K)).range :=
    (QuotientAddGroup.eq_zero_iff _).1 zero
  have ht : (2:ℕ)^n • f.cochains.cocycles z = 0 := by rw [← map_nsmul, tz, map_zero]
  have fixed := (IntermediateField.mem_fixingSubgroup_iff _ _).mp σ.2
  have van := local_trivial_geometric_vanishing (k:=k) σ.1
    (fun c hc => fixed c (IntermediateField.subset_adjoin _ _ hc)) n (f.cochains.cocycles z) ht hb
  change f.points (z.1 (f.res σ.1)) = 0 at van
  cases he : z.1 (f.res σ.1) with
  | zero => rfl
  | some x y h =>
    obtain ⟨_, e⟩ := f.coordinates x y h
    have bad := e.symm.trans ((congrArg f.points he).symm.trans van)
    cases bad

variable {A : Type} [Field A] [CharP K 3]
  [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
local notation "S" => SeparableClosure D

/-- In a square of fields above a locally soluble class, restriction through the
finite Galois stage still kills the geometric inertia character. -/
theorem square_geometric_vanishing (B : FiniteGaloisIntermediateField D S)
    (v : B →+* K) (i : D →+* A) (r : A →+* K) (comm : ∀ a, r (i a) = v (algebraMap D B a))
    (j : SquareEmbedding B v)
    (n : ℕ) (z : cocycles (Galois D) (GeometricPoints (constantModel D))) (tz : (2:ℕ)^n • z = 0)
    (sol : (fieldLocalisation (constantModel D) i).cocycles z ∈ (geometricCoboundary ((constantModel D).map i)).range)
    (σ : (geometricConstantExtension k K (SeparableClosure K)).fixingSubgroup) :
    z.1 ((squareMap j (constantModel D)).res σ.1) = 0 := by
  let W := constantModel D
  let q := QuotientAddGroup.mk' (geometricCoboundary W).range z
  have hb : (fieldLocalisation W i).hOne q = 0 := (QuotientAddGroup.eq_zero_iff _).2 sol
  have zero := squareLocalisation_zero j W i r comm q hb
  rw [squareLocalisation, subgroupCochains_restrict] at zero
  have model : (W.map (algebraMap D B)).map v = constantModel K := by simp [W, constantModel, shortModel_map]
  exact value_zero_of_local_map W model (squareMap j W) z n tz zero σ

/-- Divisibility of the valuation for a scalar Kummer function lying in a finite
stage, tested using the local elliptic cocycle on the smaller ground field. -/
theorem square_Kummer_valuation [CharP 𝓀[K] 3] (B : FiniteGaloisIntermediateField D S)
    (v : B →+* K) (i : D →+* A) (r : A →+* K) (comm : ∀ a, r (i a) = v (algebraMap D B a))
    (n m : ℕ) (z : cocycles (Galois D) (GeometricPoints (constantModel D))) (tz : (2:ℤ)^n • z = 0)
    (sol : (fieldLocalisation (constantModel D) i).cocycles z ∈ (geometricCoboundary ((constantModel D).map i)).range)
    (φ : JacobianTate.torsion (GeometricPoints (constantModel D)) n →+ ZMod m)
    (a : Bˣ) (x : Sˣ) (ζ : S) (root : x^m = Units.map (algebraMap B S).toMonoidHom a)
    (character : ∀ h : (geometricConstantExtension k D S).fixingSubgroup,
      h.1 (x:S) = ζ ^ (φ (torsionValue n z tz h.1)).val * (x:S)) :
    (m:ℤ) ∣ (normalizedValuation K (Units.map v.toMonoidHom a)).toAdd := by
  let j : SquareEmbedding B v := Classical.choice inferInstance
  let f := squareMap j (constantModel D)
  have base (b : B) : f.lift (b:S) = algebraMap K (SeparableClosure K) (v b) :=
    (squareMap_lift j (constantModel D) _).trans (j.agrees b)
  have hr : (Units.map f.lift.toMonoidHom x)^m = Units.map (algebraMap K (SeparableClosure K)).toMonoidHom
      (Units.map v.toMonoidHom a) := by
    rw [← map_pow, root]
    exact Units.ext (base (a:B))
  apply valuation_dvd_of_geometric_fixed_root (k:=k) m _ (Units.map f.lift.toMonoidHom x) hr
  intro σ
  let h : (geometricConstantExtension k D S).fixingSubgroup := ⟨f.res σ.1, restrict_geometric f σ⟩
  have tn : (2:ℕ)^n • z = 0 := by exact_mod_cast tz
  have van : torsionValue n z tz h.1 = 0 :=
    Subtype.ext (square_geometric_vanishing B v i r comm j n z tn sol σ)
  have eq := character h
  rw [van, map_zero, ZMod.val_zero, pow_zero, one_mul] at eq
  exact (f.intertwines σ.1 (x:S)).symm.trans (congrArg f.lift eq)

end
end Fpt.MilneConstant.ShaTate

