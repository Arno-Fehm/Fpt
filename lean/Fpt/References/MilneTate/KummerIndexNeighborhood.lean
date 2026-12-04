import Fpt.References.MilneGoodReduction.GoodReductionTorsion
import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.AddSubMap

/-! The neighborhood of infinity on an integral Weierstrass model.
The symmetric abscissae of two points give projective coordinates which
detect when both points reduce to infinity. -/
namespace Fpt.MilneTate
noncomputable section
open WeierstrassCurve WeierstrassCurve.Affine IsLocalRing
attribute [local instance] Classical.decEq

variable {K Γ : Type*} [Field K] [LinearOrderedCommGroupWithZero Γ]

/-- In the projective x-coordinate, this is the residue class of infinity. -/
def NearInfinity (v : Valuation K Γ) {E : WeierstrassCurve K} (P : E.toAffine.Point) : Prop :=
  v (P.xRep 1) < v (P.xRep 0)

@[simp] theorem near_zero (v : Valuation K Γ) (E : WeierstrassCurve K) :
    NearInfinity v (0 : E.toAffine.Point) := by simp [NearInfinity]

@[simp] theorem near_some (v : Valuation K Γ) {E : WeierstrassCurve K} {x y : K}
    (h : E.toAffine.Nonsingular x y) : NearInfinity v (Affine.Point.some _ _ h) ↔ 1 < v x := by
  simp [NearInfinity]

@[simp] theorem near_neg (v : Valuation K Γ) {E : WeierstrassCurve K} (P : E.toAffine.Point) :
    NearInfinity v (-P) ↔ NearInfinity v P := by simp [NearInfinity]

def DominantFirst (v : Valuation K Γ) (f : Fin 3 → K) : Prop :=
  v (f 1) < v (f 0) ∧ v (f 2) < v (f 0)

theorem dominant_smul (v : Valuation K Γ) {t : K} (ht : t ≠ 0) (f : Fin 3 → K) :
    DominantFirst v (t • f) ↔ DominantFirst v f := by
  simp only [DominantFirst,Pi.smul_apply,smul_eq_mul,map_mul,
    mul_lt_mul_iff_right₀ (v.pos_iff.mpr ht)]

private theorem pair_dominant (v : Valuation K Γ) (x y : K) :
    (v (x+y) < v x*v y ∧ 1 < v x*v y) ↔ 1 < v x ∧ 1 < v y := by
  constructor
  · intro ⟨hs,hp⟩
    have one {a b : K} (hs : v (a+b) < v a*v b) (hp : 1 < v a*v b) : 1 < v a := by
      by_contra! h
      have hb : 1 < v b := by
        by_contra! hb
        exact hp.not_ge ((mul_le_mul' h hb).trans (one_mul _).le)
      rw [v.map_add_eq_of_lt_right (h.trans_lt hb)] at hs
      exact hs.not_ge ((mul_le_mul' h (le_refl (v b))).trans (one_mul _).le)
    exact ⟨one hs hp,one (a:=y) (b:=x) (by rwa [add_comm,mul_comm (v y)]) (by rwa [mul_comm (v y)])⟩
  · rintro ⟨hx,hy⟩
    have px : v x < v x*v y := lt_mul_of_one_lt_right (zero_lt_one.trans hx) hy
    have py : v y < v x*v y := lt_mul_of_one_lt_left (zero_lt_one.trans hy) hx
    exact ⟨(v.map_add _ _).trans_lt (max_lt px py),hx.trans px⟩

/-- Dominance of the first symmetric coordinate detects exactly pairs
whose two abscissae specialize to infinity, including the point O itself. -/
theorem dominant_sym2x (v : Valuation K Γ) {E : WeierstrassCurve K} (P Q : E.toAffine.Point) :
    DominantFirst v (P.sym2x Q) ↔ NearInfinity v P ∧ NearInfinity v Q := by
  cases P <;> cases Q <;> simp [← Affine.Point.zero_def,DominantFirst,NearInfinity,pair_dominant] <;>
    exact fun h => zero_lt_one.trans h

private theorem value_of_residue_zero (v : Valuation K Γ) (z : v.integer)
    (h : residue v.integer z = 0) : v (z:K) < 1 := by
  have h' := (residue_eq_zero_iff z).mp h
  rw [IsLocalRing.mem_maximalIdeal,mem_nonunits_iff] at h'
  exact Valuation.Integer.not_isUnit_iff_valuation_lt_one.mp h'

private theorem value_of_residue_one (v : Valuation K Γ) (z : v.integer)
    (h : residue v.integer z = 1) : v (z:K) = 1 :=
  (Valuation.integer.integers v).one_of_isUnit (isUnit_of_map_unit (residue v.integer) z (h ▸ isUnit_one))

private theorem dominant_addSubMap (v : Valuation K Γ) (E : WeierstrassCurve K)
    [E.IsIntegral v.integer] {x y u w : K} (h : E.toAffine.Nonsingular x y)
    (h' : E.toAffine.Nonsingular u w) (hx : 1 < v x) (hu : 1 < v u) :
    DominantFirst v (fun i => (addSubMap E i).eval
      ((Affine.Point.some _ _ h).sym2x (Affine.Point.some _ _ h'))) := by
  let R := v.integer
  let M := integralModel R E
  have hx0 : x ≠ 0 := by rintro rfl; simp at hx
  have hu0 : u ≠ 0 := by rintro rfl; simp at hu
  have ix {t : K} (ht : 1 < v t) : v t⁻¹ < 1 := by
    rw [map_inv₀,inv_lt_one₀ (zero_lt_one.trans ht)]; exact ht
  let a : R := ⟨x⁻¹,(ix hx).le⟩
  let b : R := ⟨u⁻¹,(ix hu).le⟩
  have red {t : K} (ht : 1 < v t) : residue R ⟨t⁻¹,(ix ht).le⟩ = 0 := by
    rw [residue_eq_zero_iff,IsLocalRing.mem_maximalIdeal,mem_nonunits_iff]
    exact fun h => (ix ht).ne ((Valuation.integer.integers v).one_of_isUnit h)
  have ra : residue v.integer a = 0 := red hx
  have rb : residue v.integer b = 0 := red hu
  let A := 1-M.b₄*a*b-M.b₆*(a*b^2+a^2*b)-M.b₈*(a*b)^2
  let B := 2*(a+b)+M.b₂*a*b+M.b₄*(a*b^2+a^2*b)+M.b₆*(a*b)^2
  let C := (a-b)^2
  have av : v (A:K) = 1 := value_of_residue_one v _ (by simp [A,ra,rb])
  have bv : v (B:K) < 1 := value_of_residue_zero v _ (by simp [B,ra,rb])
  have cv : v (C:K) < 1 := value_of_residue_zero v _ (by simp [C,ra,rb])
  let s := (x*u)^2
  have hs : s ≠ 0 := pow_ne_zero _ (mul_ne_zero hx0 hu0)
  have coetwo : ((2:R):K)=2 := rfl
  rw [Affine.Point.addSubMap_sym2x_some_some]
  have vec : ![(x*u)^2-E.b₄*(x*u)-E.b₆*(x+u)-E.b₈,
      2*(x+u)*(x*u)+E.b₂*(x*u)+E.b₄*(x+u)+E.b₆,(x-u)^2] = s • ![(A:K),(B:K),(C:K)] := by
    ext i
    fin_cases i <;>
      simp [s,A,B,C,a,b,M,coetwo,show ((algebraMap R K) : R → K) = Subtype.val from rfl,
        ← integralModel_b₂_eq R E,← integralModel_b₄_eq R E,← integralModel_b₆_eq R E,
        ← integralModel_b₈_eq R E] <;> field_simp <;> ring
  rw [vec,dominant_smul v hs]
  change v (B:K) < v (A:K) ∧ v (C:K) < v (A:K)
  rwa [av,and_iff_right bv]

/-- On every integral Weierstrass equation the points reducing to infinity
are closed under addition. No good-reduction hypothesis is needed. -/
def formalNeighborhood (v : Valuation K Γ) (E : WeierstrassCurve K) [E.IsIntegral v.integer] :
    AddSubgroup E.toAffine.Point where
  carrier := NearInfinity v
  zero_mem' := near_zero v E
  neg_mem' := fun {P} hp => (near_neg v P).mpr hp
  add_mem' := by
    rintro (_ | ⟨x,y,h⟩) (_ | ⟨u,w,h'⟩) hp hq
    · exact near_zero v E
    · simpa only [← Affine.Point.zero_def,zero_add] using hq
    · simpa only [← Affine.Point.zero_def,add_zero] using hp
    · obtain ⟨t,ht,he⟩ := (Affine.Point.some _ _ h).sym2x_add_sub_eq_addSubMap_sym2x (.some _ _ h')
      have hd := dominant_addSubMap v E h h' ((near_some v h).mp hp) ((near_some v h').mp hq)
      rw [← he,dominant_smul v ht,dominant_sym2x] at hd
      exact hd.1

end
end Fpt.MilneTate
