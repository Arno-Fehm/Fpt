import Fpt.References.MilneConstant.SupersingularGroundGalois
import Fpt.References.MilneConstant.TateOddFrobenius
import Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.Basic

/-! The integral two-adic Tate isogeny comparison for the endomorphisms
of the constant elliptic curve over every finite field of characteristic three. -/
namespace Fpt.MilneConstant.Supersingular
open TauCeti TauCeti.Isogeny Fpt.CharThree AddCommGroup
noncomputable section
attribute [local instance] Classical.decEq
variable {F K : Type} [Field F] [Field K] [CharP F 3] [CharP K 3]
variable [Fintype F] [Algebra (ZMod 3) F] [Algebra F K] [Algebra.IsAlgebraic F K] [IsSepClosed K]
local notation "R" => ℤ_[2]
private local instance elliptic {k : Type} [Field k] [CharP k 3] : (constantModel k).IsElliptic :=
  shortModel_elliptic one_ne_zero

/-- The two-adic span of point actions of algebraic endomorphisms defined over `F`. -/
def groundSpan (j : F →+* K) : Submodule R (Module.End R (tateModule 2 (E K))) :=
  Submodule.span R (tateModule.map (ℓ:=2) '' ((groundEndomorphism j).range : Set (AddMonoid.End (E K))))

private theorem groundSpan_id (j : F →+* K) : LinearMap.id ∈ groundSpan j := by
  have mem : tateModule.map (ℓ:=2) (1 : AddMonoid.End (E K)) ∈ groundSpan j :=
    Submodule.subset_span ⟨(1 : AddMonoid.End (E K)), (groundEndomorphism j).range.one_mem,rfl⟩
  exact mem

private theorem one_cycle_over_ground (j : F →+* K) :
    ∃ b : Isogeny.Hom (constantModel F) (constantModel F),
      groundEndomorphism j b (rootPoint (0:K) (by simp))=rootPoint (1:K) (by simp) := by
  have hc : cycle.toAddMonoidHom ∈ (pointRepresentation (constantModel F)).range :=
    modelPoints_algebraic _ (fixes_model (1:Fˣ) 1 (by simp) (by simp))
  obtain ⟨b,hb⟩ := hc
  have e := groundEndomorphism_basePoint j b (rootPoint (0:F) (by simp))
  have act : b.pointMap (rootPoint (0:F) (by simp)) = rootPoint (1:F) (by simp) := by
    change (pointRepresentation (constantModel F) b) _=_
    rw [hb]
    change cycle (rootPoint (0:F) (by simp))=rootPoint (1:F) (by simp)
    simpa using cycle_root (0:F) (by simp) (by simp)
  rw [act] at e
  have pts (x : F) (hx : x^3=x) (hy : (j x)^3=j x) :
      basePoint j (rootPoint x hx) = rootPoint (j x) hy := by
    change WeierstrassCurve.Affine.Point.equivOfEq _ ((rootPoint x hx).mapAlong j j.injective)=_
    simp only [rootPoint,WeierstrassCurve.Affine.Point.mapAlong_some,WeierstrassCurve.Affine.Point.equivOfEq_some,map_zero]
  rw [pts 0 (by simp) (by simp),pts 1 (by simp) (by simp)] at e
  exact ⟨b,by simpa only [map_zero,map_one] using e⟩

private theorem sqrt_neg_one_even {h : ℕ} (card : Fintype.card F=3^h) (even : Even h) :
    ∃ i : Fˣ, (i:F)^2= -1 := by
  have square : IsSquare (-1:F) := by
    rw [FiniteField.isSquare_neg_one_iff,card]
    obtain ⟨m,hm⟩ := even
    rw [show h=2*m by omega, pow_mul]
    have eq := (show Nat.ModEq 4 (3^2) 1 by decide).pow m
    have val : (3^2)^m%4=1 := by simpa [Nat.ModEq] using eq
    omega
  obtain ⟨i,hi⟩ := square
  have hne : i ≠ 0 := by
    intro hz; rw [hz,zero_mul] at hi; exact one_ne_zero (neg_eq_zero.mp hi)
  exact ⟨Units.mk0 i hne,by simpa only [Units.val_mk0,pow_two] using hi.symm⟩

/-- Every Tate-module endomorphism commuting with arithmetic Frobenius
belongs to the integral span of actual endomorphisms over the finite field. -/
theorem finite_field_tate_endomorphisms (f : Module.End R (tateModule 2 (E K)))
    (comm : ∀ x, f (tateModule.map (constantCoefficientAction
      (FiniteField.frobeniusAlgEquivOfAlgebraic F K).toRingHom) x)
      = tateModule.map (constantCoefficientAction (FiniteField.frobeniusAlgEquivOfAlgebraic F K).toRingHom) (f x)) :
    f ∈ groundSpan (algebraMap F K) := by
  let j := algebraMap F K
  let h := Module.finrank (ZMod 3) F
  have card : Fintype.card F=3^h := by rw [Module.card_eq_pow_finrank (K:=ZMod 3), ZMod.card]
  rcases Nat.even_or_odd h with even|odd
  · obtain ⟨i,hi⟩ := sqrt_neg_one_even card even
    change f ∈ Submodule.span R _
    rw [ground_tate_span j i hi]
    trivial
  obtain ⟨e⟩ := rank_two (K:=K)
  let : Module.Finite R (tateModule 2 (E K)) := Module.Finite.equiv e.symm
  obtain ⟨b,hb⟩ := one_cycle_over_ground j
  let s := groundEndomorphism j b
  let t := tateModule.map (ℓ:=2) s
  let p := rootPoint (0:K) (by simp)
  have cover (x : AddSubgroup.torsionBy (E K) (2:ℤ)) : x.1=0 ∨ x.1=p ∨ x.1=s p ∨ x.1=p+s p := by
    change x.1=0 ∨ x.1=rootPoint 0 _ ∨ x.1=groundEndomorphism j b (rootPoint 0 _) ∨ x.1=rootPoint 0 _+groundEndomorphism j b (rootPoint 0 _)
    rw [hb,root_zero_add_one]; exact two_torsion_cases x
  obtain ⟨v,hv⟩ := cyclic_vector_of_two constant_divisible s p (rootPoint_two _ _) cover
  let σ := FiniteField.frobeniusAlgEquivOfAlgebraic F K
  let Φ := tateModule.map (ℓ:=2) (constantCoefficientAction σ.toRingHom)
  have eqv (x) : Φ (t x) = t (Φ x) := by
    apply Subtype.ext; funext n
    exact (groundEndomorphism_equivariant j σ.toRingHom (RingHom.ext σ.commutes) b (x.1 n)).symm
  have sq (x) : Φ (Φ x)=(-3:R)^h • x := by
    rw [← show (((-3:ℤ)^h : ℤ):R)=(-3:R)^h from by push_cast; rfl, Int.cast_smul_eq_zsmul]
    exact galoisFrobenius_tate_sq F x
  obtain ⟨a,d,ef⟩ := odd_frobenius_centralizer e t Φ f v hv eqv comm odd sq
  have ht : t ∈ groundSpan j := Submodule.subset_span ⟨s,⟨b,rfl⟩,rfl⟩
  rw [ef]
  exact (groundSpan j).add_mem ((groundSpan j).smul_mem _ (groundSpan_id j)) ((groundSpan j).smul_mem _ ht)

end
end Fpt.MilneConstant.Supersingular
