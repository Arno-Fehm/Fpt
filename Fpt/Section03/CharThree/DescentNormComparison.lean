import Fpt.Section03.CharThree.TwistNormIntersection
import Fpt.Section03.CharThree.RamifiedNorm

/-! Comparing the stabilizer formulation of the norm-intersection lemma
with norms from the genuine quadratic extension of the coefficient field. -/
namespace Fpt.CharThree
noncomputable section
open Fpt.Kummer Fpt.EllipticGalois Fpt.EllipticReduction
open WeierstrassCurve.Affine
open scoped WeierstrassCurve.Affine
attribute [local instance] Classical.decEq

private theorem point_over_fixed_field {K L T : Type} [Field K] [Field L] [Field T]
    [Algebra K L] [Algebra K T] [Algebra L T] [IsScalarTower K L T] [IsGalois L T]
    (W : WeierstrassCurve K) (P : Points W T) (hf : ∀g : Gal(T/L), (g.restrictScalars K) • P=P) :
    ∃ R : Points W L, Point.map (W':=W.toAffine) (IsScalarTower.toAlgHom K L T) R=P := by
  cases P with
  | zero => exact ⟨0,rfl⟩
  | some x y hn =>
    have co (g : Gal(T/L)) : g x=x ∧ g y=y := Point.some.inj (hf g)
    obtain ⟨x₀,rfl⟩ := (InfiniteGalois.mem_range_algebraMap_iff_fixed x).mpr (fun g => (co g).1)
    obtain ⟨y₀,rfl⟩ := (InfiniteGalois.mem_range_algebraMap_iff_fixed y).mpr (fun g => (co g).2)
    let j := IsScalarTower.toAlgHom K L T
    have hp : (W.toAffine⁄L).Nonsingular x₀ y₀ := (W.toAffine.baseChange_nonsingular j.injective ..).mp hn
    exact ⟨.some _ _ hp,rfl⟩

variable {F : Type} [Field F] [CharP F 3]
local notation "S" => SeparableClosure F
local notation "G" => Gal(SeparableClosure F/F)

private def normInclusion (W : WeierstrassCurve F) (E : Type) [Field E] [Algebra F E] [DecidableEq E] :
    W.toAffine.Point →+ Points W E := Point.baseChange (W':=W.toAffine) F E

private def normSum (W : WeierstrassCurve F) {E : Type} [Field E] [Algebra F E] [DecidableEq E]
    (θ : Gal(E/F)) (R : Points W E) : Points W E := R+θ • R

set_option maxHeartbeats 1600000 in
/-- A representative lying in both local Kummer images is zero if every
norm from the square-root extension is a double over the ground field. -/
theorem kummer_intersection_zero_of_norm {a t s : F} (ha : a≠0) (ht : t≠0) (hs : s≠0)
    {E : Type} [Field E] [Algebra F E] [DecidableEq E] (j : E →ₐ[F] S) {w : E}
    (hu : j w≠0) (h : algebraMap F S s=(j w)^2*algebraMap F S t) (θ : Gal(E/F)) {τ : G}
    (moved : τ (j w)≠j w) (comm : ∀r : E, j (θ r)=τ (j r))
    (norm : ∀ Y : (shortModel (t^2*a) (t^3*a)).toAffine.Point,
      (∃ R : Points (shortModel (t^2*a) (t^3*a)) E,
        normInclusion (shortModel (t^2*a) (t^3*a)) E Y=normSum (shortModel (t^2*a) (t^3*a)) θ R) →
        ∃ Z, (2:ℕ) • Z=Y)
    (x : HOneTwo (geometricCoboundary (shortModel (t^2*a) (t^3*a))))
    (x₁ : forget (geometricCoboundary (shortModel (t^2*a) (t^3*a))) x=0)
    (x₂ : forget (geometricCoboundary (shortModel (s^2*a) (s^3*a))) (absoluteTwistHOneTwo ha ht hs x)=0) :
    x=0 := by
  let W := shortModel (t^2*a) (t^3*a)
  let := j.toAlgebra
  let : IsGalois E S := IsGalois.tower_top_of_isGalois F E S
  let i : Points W F →+ Points W S := Point.map (W':=W.toAffine) (Algebra.ofId F S)
  let iE : Points W F →+ Points W E := Point.map (W':=W.toAffine) (Algebra.ofId F E)
  let M : Points W E →+ Points W S := Point.map (W':=W.toAffine) j
  have factor (Y : Points W F) : M (iE Y)=i Y := Point.map_baseChange (W':=W.toAffine) j Y
  have equiv (R : Points W E) : M (θ • R)=τ • M R := by
    cases R with
    | zero => rfl
    | some x y h =>
      change Point.some (j (θ x)) (j (θ y)) _ = Point.some (τ (j x)) (τ (j y)) _
      simp only [comm]
  obtain ⟨z,rfl⟩ := QuotientAddGroup.mk'_surjective _ x
  obtain ⟨r,p,rf,rnorm,rep⟩ := (actual_twist_intersection_is_norm ha ht hs hu h moved z).mp ⟨x₁,x₂⟩
  obtain ⟨R,hR⟩ := point_over_fixed_field (L:=E) W r (fun g => rf ⟨g.restrictScalars F,g.commutes w⟩)
  have fixed (g : G) : g • ((2:ℕ) • p)=(2:ℕ) • p := by
    apply sub_eq_zero.mp
    rw [smul_comm g (2:ℕ),←nsmul_sub,←rep g]
    exact congrArg (fun c : cocycles G (Geometric a t S) => c.val g) z.property
  obtain ⟨Y,hY⟩ := point_over_fixed_field (L:=F) W (2 • p) (fun g => fixed (g.restrictScalars F))
  have hN : iE Y=R+θ • R := by
    apply Point.map_injective (W':=W.toAffine) j
    change M (iE Y)=M (R+θ • R)
    rw [factor,map_add,equiv]
    change M R=r at hR
    change i Y=2 • p at hY
    rw [hR,hY,rnorm]
  obtain ⟨Z,hZ⟩ := norm Y ⟨R,hN⟩
  let ZF : Points W F := Z
  have zd : (2:ℕ) • ZF=Y := hZ
  have hZ' : (2:ℕ) • i ZF=2 • p := (map_nsmul i 2 ZF).symm.trans ((congrArg i zd).trans hY)
  let w₂ : torsionTwo (Geometric a t S) := ⟨p-i ZF,by change (2:ℕ) • (p-i ZF)=0; rw [nsmul_sub,hZ',sub_self]⟩
  apply (QuotientAddGroup.eq_zero_iff _).mpr
  refine ⟨w₂,Subtype.ext (Subtype.ext (funext (fun g => ?_)))⟩
  change g • (p-i ZF)-(p-i ZF)=z.val.val g
  have inv : g • i ZF=i ZF := Point.map_baseChange (W':=W.toAffine) g.toAlgHom ZF
  rw [smul_sub,inv,rep g]
  abel

set_option synthInstance.maxHeartbeats 160000 in
set_option maxHeartbeats 1400000 in
/-- The norm test may be taken in the standard algebra F[√(s/t)], with
its ordinary quadratic conjugation. The stabilizer and the embedding into
the separable closure are constructed here from the twist ratio. -/
theorem kummer_intersection_zero_over_quadratic {a t s : F} (ha : a≠0) (ht : t≠0) (hs : s≠0)
    [Fact (∀r : F, r^2≠s/t+0*r)]
    (norm : ∀ Y : (shortModel (t^2*a) (t^3*a)).toAffine.Point,
      (∃ R : Points (shortModel (t^2*a) (t^3*a)) (QuadraticAlgebra F (s/t) 0),
        quadraticInclusion (shortModel (t^2*a) (t^3*a)) Y=quadraticNormSum (shortModel (t^2*a) (t^3*a)) R) →
        ∃ Z, (2:ℕ) • Z=Y)
    (x : HOneTwo (geometricCoboundary (shortModel (t^2*a) (t^3*a))))
    (x₁ : forget (geometricCoboundary (shortModel (t^2*a) (t^3*a))) x=0)
    (x₂ : forget (geometricCoboundary (shortModel (s^2*a) (s^3*a))) (absoluteTwistHOneTwo ha ht hs x)=0) :
    x=0 := by
  let d := s/t
  let E := QuadraticAlgebra F d 0
  obtain ⟨u,hu,he⟩ := exists_twist_scale ht hs
  have hn : ¬IsSquare d := by
    rintro ⟨r,hr⟩
    apply (Fact.out (p:=∀r:F,r^2≠s/t+0*r)) r
    simpa only [zero_mul,add_zero,pow_two] using hr.symm
  have hd : u^2=algebraMap F S d := by
    rw [show d=s/t from rfl,map_div₀]
    exact (eq_div_iff ((_root_.map_ne_zero _).2 ht)).mpr he.symm
  let j : E →ₐ[F] S := QuadraticAlgebra.lift ⟨u,by
    simpa only [←pow_two,zero_smul,add_zero,←Algebra.algebraMap_eq_smul_one] using hd⟩
  let w : E := QuadraticAlgebra.omega
  have hw : j w=u := by
    change (0:F) • (1:S)+(1:F) • u=u
    simp
  obtain ⟨τ,hτ⟩ := exists_flipped_scale ht he hn
  have hflip := (Fpt.Multiquadratic.root_conjugate hd τ).resolve_left hτ
  let θ := Fpt.RamifiedQuadratic.conjugation d
  have hω : θ w= -w := by
    ext
    · simp [θ,w]
      change 0= -(0:F)
      simp
    · simp [θ,w]
      rfl
  have hj : j.comp θ.toAlgHom=τ.toAlgHom.comp j := by
    apply QuadraticAlgebra.algHom_ext
    change j (θ w)=τ (j w)
    rw [hω,map_neg,hw,hflip]
  apply kummer_intersection_zero_of_norm ha ht hs j (w:=w) (by rwa [hw]) (by rwa [hw]) θ
    (τ:=τ) (by rwa [hw]) (fun r => DFunLike.congr_fun hj r) _ x x₁ x₂
  intro Y hNorm
  obtain ⟨Q,hQ⟩ := hNorm
  apply norm Y
  refine ⟨Q,?_⟩
  let W := shortModel (t^2*a) (t^3*a)
  have inc : quadraticInclusion (d:=d) W Y=normInclusion W E Y := by cases Y <;> rfl
  refine inc.trans (hQ.trans ?_)
  rfl

end
end Fpt.CharThree
