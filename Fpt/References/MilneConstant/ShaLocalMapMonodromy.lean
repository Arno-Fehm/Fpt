import Fpt.References.MilneConstant.ShaLocalCharacter
import Fpt.References.MilneConstant.LocalRestriction

/-! Local solubility kills geometric monodromy for *every* prolongation to a completion. -/
namespace Fpt.MilneConstant.ShaTate
noncomputable section
open Fpt.CharThree Fpt.EllipticGalois Fpt.Kummer FunctionField ValuativeRel TauCeti
open Polynomial
attribute [local instance] Classical.decEq
set_option maxHeartbeats 1300000
set_option synthInstance.maxHeartbeats 100000

variable {k D K : Type} [Field k] [CharP k 3] [Finite k] [Field D] [Field K]
  [Algebra k (SeparableClosure D)] [Algebra k (SeparableClosure K)]

/-- Every field embedding preserves the elements algebraic over the finite constants,
even when its action on the chosen finite constant field is a nonidentity Frobenius. -/
theorem map_separable_constant {S T : Type} [Field S] [Field T] [Algebra k S] [Algebra k T]
    (j : S →+* T) {x : S} (hx : x ∈ separableClosure k S) :
    j x ∈ separableClosure k T := by
  obtain ⟨d, hd⟩ := finite_frobenius_period hx
  have root : j x ^ (3 ^ (d:ℕ)) = j x := (map_pow j x _).symm.trans (congrArg j hd)
  apply mem_separableClosure_iff.mpr
  apply (galois_poly_separable (K:=k) 3 (3 ^ (d:ℕ)) (dvd_pow_self _ d.ne_zero)).of_dvd
  exact minpoly.dvd k _ (by rw [map_sub, map_pow, aeval_X, root, sub_self])

/-- Restriction along a prolongation preserves the geometric Galois subgroup. -/
theorem restrict_geometric {W : WeierstrassCurve D} {V : WeierstrassCurve K}
    (f : LocalMap W V) (σ : (geometricConstantExtension k K (SeparableClosure K)).fixingSubgroup) :
    f.res σ.1 ∈ (geometricConstantExtension k D (SeparableClosure D)).fixingSubgroup := by
  apply (IntermediateField.mem_fixingSubgroup_iff _ _).mpr
  have fixes := (IntermediateField.mem_fixingSubgroup_iff _ _).mp σ.2
  intro x hx
  induction hx using IntermediateField.adjoin_induction with
  | mem y hy =>
    apply f.lift.injective
    exact (f.intertwines σ.1 y).trans
      (fixes _ (IntermediateField.subset_adjoin _ _ (map_separable_constant f.lift hy)))
  | algebraMap y => exact (f.res σ.1).commutes y
  | add _ _ _ _ e e' => rw [map_add, e, e']
  | inv _ _ e => rw [map_inv₀, e]
  | mul _ _ _ _ e e' => rw [map_mul, e, e']

variable [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K] [CharP K 3]

omit [Finite k] in
private theorem local_zero {V : WeierstrassCurve K} (hv : V = constantModel K)
    (σ : (geometricConstantExtension k K (SeparableClosure K)).fixingSubgroup)
    (n : ℕ) (u : cocycles (Galois K) (GeometricPoints V))
    (tors : (2:ℕ)^n • u = 0) (boundary : u ∈ (geometricCoboundary V).range) : u.1 σ.1 = 0 := by
  subst V
  have fixes := (IntermediateField.mem_fixingSubgroup_iff _ _).mp σ.2
  exact local_trivial_geometric_vanishing (k:=k) σ.1
    (fun c hc => fixes c (IntermediateField.subset_adjoin _ _ hc)) n u tors boundary

/-- If the localized elliptic class is zero, a geometric local automorphism evaluates
the original torsion cocycle to zero along any prolongation of the base embedding. -/
theorem vanishes_after_prolongation (v : D →+* K)
    (f : LocalMap (constantModel D) ((constantModel D).map v))
    (agree : ∀ a : D, f.lift (algebraMap D (SeparableClosure D) a) =
      algebraMap K (SeparableClosure K) (v a))
    (n : ℕ) (z : cocycles (Galois D) (GeometricPoints (constantModel D)))
    (tors : (2:ℕ)^n • z = 0) (boundary : (fieldLocalisation (constantModel D) v).cocycles z ∈
      (geometricCoboundary ((constantModel D).map v)).range)
    (σ : (geometricConstantExtension k K (SeparableClosure K)).fixingSubgroup) :
    z.1 (f.res σ.1) = 0 := by
  let W := constantModel D
  have eqH := f.hOne_eq (canonicalLocalMap W v) (fun a => (agree a).trans (canonicalLocalMap_base W v a).symm)
  rw [canonicalLocalMap_hOne] at eqH
  have hb : f.cochains.cocycles z ∈ (geometricCoboundary (W.map v)).range := by
    apply (QuotientAddGroup.eq_zero_iff _).1
    exact (DFunLike.congr_fun eqH (QuotientAddGroup.mk' (geometricCoboundary W).range z)).trans
      ((QuotientAddGroup.eq_zero_iff _).2 boundary)
  have ht : (2:ℕ)^n • f.cochains.cocycles z = 0 := by rw [← map_nsmul, tors, map_zero]
  have vanished := local_zero (k:=k) (show (constantModel D).map v = constantModel K by
    simp [constantModel, shortModel_map]) σ n (f.cochains.cocycles z) ht hb
  change f.points (z.1 (f.res σ.1)) = 0 at vanished
  cases he : z.1 (f.res σ.1) with
  | zero => rfl
  | some x y h =>
    obtain ⟨_, e⟩ := f.coordinates x y h
    have bad := e.symm.trans ((congrArg f.points he).symm.trans vanished)
    cases bad

/-- Local solubility controls the true normalized valuation of a scalar Kummer
representative of the *global* geometric elliptic cocycle. Only the equality on
the geometric subgroup, where the coefficients are constant, is required. -/
theorem global_elliptic_Kummer_valuation (v : D →+* K)
    (n m : ℕ) (z : cocycles (Galois D) (GeometricPoints (constantModel D)))
    (tz : (2:ℤ)^n • z = 0)
    (hb : (fieldLocalisation (constantModel D) v).cocycles z ∈
      (geometricCoboundary ((constantModel D).map v)).range)
    (φ : JacobianTate.torsion (GeometricPoints (constantModel D)) n →+ ZMod m)
    (a : Dˣ) (x : (SeparableClosure D)ˣ) (ζ : SeparableClosure D)
    (root : x^m = Units.map (algebraMap D (SeparableClosure D)).toMonoidHom a)
    (character : ∀ h : (geometricConstantExtension k D (SeparableClosure D)).fixingSubgroup,
      h.1 (x:SeparableClosure D) = ζ ^ (φ (torsionValue n z tz h.1)).val * (x:SeparableClosure D)) :
    (m:ℤ) ∣ (normalizedValuation K (Units.map v.toMonoidHom a)).toAdd := by
  have : CharP 𝓀[K] 3 := by
    apply (CharP.charP_iff_prime_eq_zero Nat.prime_three).mpr
    have h : (3 : 𝒪[K]) = 0 := Subtype.ext (CharP.cast_eq_zero K 3)
    exact (map_ofNat (IsLocalRing.residue 𝒪[K]) 3).symm.trans
      ((congrArg (IsLocalRing.residue 𝒪[K]) h).trans (map_zero _))
  let f := canonicalLocalMap (constantModel D) v
  have hr : (Units.map f.lift.toMonoidHom x)^m =
      Units.map (algebraMap K (SeparableClosure K)).toMonoidHom (Units.map v.toMonoidHom a) := by
    rw [← map_pow, root]
    exact Units.ext (canonicalLocalMap_base _ _ (a:D))
  apply valuation_dvd_of_geometric_fixed_root (k:=k) m _ (Units.map f.lift.toMonoidHom x) hr
  intro σ
  let h : (geometricConstantExtension k D (SeparableClosure D)).fixingSubgroup :=
    ⟨f.res σ.1, restrict_geometric f σ⟩
  have ht : (2:ℕ)^n • z = 0 := by exact_mod_cast tz
  have van : torsionValue n z tz h.1 = 0 := Subtype.ext
    (vanishes_after_prolongation v f (canonicalLocalMap_base _ _) n z ht hb σ)
  have fixed := character h
  rw [van, map_zero, ZMod.val_zero, pow_zero, one_mul] at fixed
  exact (f.intertwines σ.1 (x:SeparableClosure D)).symm.trans (congrArg f.lift fixed)

end
end Fpt.MilneConstant.ShaTate
