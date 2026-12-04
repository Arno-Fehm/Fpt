import Fpt.Section02.CoefficientCertificates
import Fpt.Section02.PolynomialHeights

/-! Completeness of the polynomial checks in Lemma 2.29. -/
namespace Fpt.CoefficientCertificates
open Polynomial
noncomputable section
variable {p : ℕ} [hp : Fact p.Prime] {k : Type} [Field k] [Finite k] [CharP k p] [Algebra (ZMod p) k]

omit [Finite k] in
theorem primeEval_eq_aeval (b : k) (f : Uni p) : primeEval b f = aeval b f := by
  change f.eval₂ _ b = f.eval₂ _ b
  congr 1
  exact Subsingleton.elim _ _

omit [Finite k] in
theorem specializePoly_onto (B : PowerBasis (ZMod p) k) :
    Function.Surjective (specializePoly B.gen) := by
  apply Polynomial.map_surjective
  intro y
  obtain ⟨f,hf⟩ := B.exists_eq_aeval' y
  exact ⟨f,(primeEval_eq_aeval _ _).trans hf.symm⟩

omit [Finite k] in
theorem congr_mod_minpoly (B : PowerBasis (ZMod p) k) {x y : Bi p}
    (h : specializePoly B.gen x = specializePoly B.gen y) :
    C (minpoly (ZMod p) B.gen) ∣ x-y := by
  rw [C_dvd_iff_dvd_coeff]
  intro n
  apply minpoly.dvd
  have hc := congrArg (fun z : Polynomial k => z.coeff n) h
  change (x.map (primeEval B.gen)).coeff n = (y.map (primeEval B.gen)).coeff n at hc
  simp only [coeff_map,primeEval_eq_aeval] at hc
  rw [coeff_sub,map_sub,hc,sub_self]

omit [Finite k] [Algebra (ZMod p) k] in
@[simp] theorem specializePoly_gen (b : k) : specializePoly b (gen p) = C b := by
  simp [specializePoly,gen,primeEval]
omit [Finite k] [Algebra (ZMod p) k] in
@[simp] theorem specializePoly_X (b : k) : specializePoly (p := p) b X = X := by simp [specializePoly]
omit [Finite k] in
@[simp] theorem specializePoly_include (b : k) (f : Uni p) :
    specializePoly b (includeT f) = f.map (algebraMap (ZMod p) k) := by
  simp only [specializePoly,includeT,coe_mapRingHom,map_map]
  congr 1
  exact Subsingleton.elim _ _

omit [CharP k p] in
/-- Present any rational function with a nonzero denominator over F_p. -/
theorem prime_denominator (w : RatFunc k) : ∃ (E : Uni p) (Z : Polynomial k), E ≠ 0 ∧
    w = algebraMap k[X] (RatFunc k) Z /
      algebraMap _ _ (E.map (algebraMap (ZMod p) k)) := by
  obtain ⟨E,hE,c,hc⟩ := commonDenominator (k := ZMod p) w.denom w.denom_ne_zero
  have hc' : c ≠ 0 := by intro hz; simp [hz] at hc; exact hE hc
  refine ⟨E,w.num*c,hE,?_⟩
  rw [hc,map_mul,map_mul,mul_div_mul_right _ _ (RatFunc.algebraMap_ne_zero hc'),RatFunc.num_div_denom]

omit [Finite k] [CharP k p] in
/-- Numerator of the generator class test: g(T)-β divides M(g(T)). -/
theorem generator_divides (B : PowerBasis (ZMod p) k) (Q : ℕ) :
    g Q X - C B.gen ∣ ((minpoly (ZMod p) B.gen).comp (g Q X)).map (algebraMap (ZMod p) k) := by
  have hd : X - C B.gen ∣ (minpoly (ZMod p) B.gen).map (algebraMap (ZMod p) k) := by
    apply dvd_iff_isRoot.mpr
    rw [IsRoot.def,eval_map,← aeval_def,minpoly.aeval]
  obtain ⟨f,hf⟩ := hd
  refine ⟨f.comp (g Q X),?_⟩
  rw [Polynomial.map_comp,hf,mul_comp]
  simp [g]

private theorem clear_artinSchreier {K : Type*} [Field K] (p : ℕ) (hp : 0 < p)
    {a d b n t z e : K} (hd : d ≠ 0) (ht : t ≠ 0) (he : e ≠ 0)
    (h : a/d - b*n/t = (z/e)^p-z/e) :
    (a*t-b*n*d) * e^p = d*t*(z^p-z*e^(p-1)) := by
  have hs : e^(p-1)*e = e^p := by rw [← pow_succ,Nat.sub_add_cancel hp]
  have hr : (z/e)^p-z/e = (z^p-z*e^(p-1))/e^p := by
    rw [div_pow]
    field_simp [he]
    linear_combination z * hs
  rw [hr,div_sub_div _ _ hd ht] at h
  linear_combination (div_eq_div_iff (mul_ne_zero hd ht) (pow_ne_zero _ he)).mp h

omit [CharP k p] in
/-- Polynomial identity over k[T] before lifting it back to F_p[B,T]. -/
theorem expression_certificate {A D : Polynomial k} (hd : D ≠ 0) (β : k)
    (hβ : ∀ r : RatFunc k, ∃ a : RatFunc (ZMod p),
      asEquivalent p r (RatFunc.C β * liftConstants (algebraMap (ZMod p) k) a)) :
    ∃ (N T E J : Uni p) (I Z : Polynomial k),
      T ≠ 0 ∧ E ≠ 0 ∧ J ≠ 0 ∧ D*I = J.map (algebraMap (ZMod p) k) ∧
      (A*T.map (algebraMap (ZMod p) k) - C β*N.map (algebraMap (ZMod p) k)*D) *
        (E.map (algebraMap (ZMod p) k))^p =
      D*T.map (algebraMap (ZMod p) k) * (Z^p-Z*(E.map (algebraMap (ZMod p) k))^(p-1)) := by
  let i := algebraMap (ZMod p) k
  let ι := algebraMap k[X] (RatFunc k)
  obtain ⟨r,w,hw⟩ := hβ (ι A/ι D)
  obtain ⟨E,Z,hE,hZ⟩ := prime_denominator (p := p) w
  obtain ⟨J,hJ,I,hI⟩ := commonDenominator (k := ZMod p) D hd
  refine ⟨r.num,r.denom,E,J,I,Z,r.denom_ne_zero,hE,hJ,hI.symm,?_⟩
  have hr : liftConstants i r = ι (r.num.map i) / ι (r.denom.map i) := by
    conv_lhs => rw [← r.num_div_denom]
    rw [map_div₀,liftConstants_poly,liftConstants_poly]
  rw [show liftConstants (algebraMap (ZMod p) k) r = _ from hr,hZ] at hw
  have hEt : ι (E.map i) ≠ 0 := RatFunc.algebraMap_ne_zero ((Polynomial.map_ne_zero_iff i.injective).mpr hE)
  have hTt : ι (r.denom.map i) ≠ 0 :=
    RatFunc.algebraMap_ne_zero ((Polynomial.map_ne_zero_iff i.injective).mpr r.denom_ne_zero)
  have he := clear_artinSchreier p hp.out.pos (RatFunc.algebraMap_ne_zero hd) hTt hEt
    (by simpa only [mul_div_assoc] using hw)
  apply RatFunc.algebraMap_injective k
  simp only [map_mul,map_sub,map_pow,RatFunc.algebraMap_C]
  exact he

/-- Completeness of Lemma 2.29's arithmetic certificates, including every
output evaluated by the field formula. The actual polynomial P is prescribed. -/
theorem exists_valid_at {n Q : ℕ} (hQ : 1 < Q) (r : Fin n → RationalExpression p)
    {u : RatFunc k} (hu : ¬IsConstant u) (P₀ : Polynomial k)
    (hdef : ∀ i, (r i).Defined u (aeval u P₀)) :
    ∃ (o : Output p n) (b : k), Valid Q r o ∧ g Q u ≠ RatFunc.C b ∧
      asEquivalent p (primeEval u o.S / (g Q u - RatFunc.C b)) (RatFunc.C b * primeEval u o.H) ∧
      ∀ i, primeEval u (o.denom i) ≠ 0 ∧
        asEquivalent p ((r i).value u (aeval u P₀))
          (RatFunc.C b * primeEval u (o.num i) / primeEval u (o.denom i)) := by
  classical
  obtain ⟨B,basis,hbasis,_,_⟩ := exists_normal_presentation p k
  obtain ⟨hrat,hpoly⟩ := compressWithNormalCoordinates p k B.gen basis hbasis
  let M := minpoly (ZMod p) B.gen
  let S := M.comp (g Q X)
  obtain ⟨F,hF⟩ := generator_divides B Q
  obtain ⟨H,W₀,hW₀⟩ := hpoly F
  obtain ⟨P,hP⟩ := specializePoly_onto B P₀
  obtain ⟨W,hW⟩ := specializePoly_onto B W₀
  let a (i : Fin n) := RationalExpression.valuePoly (r i).num (X : Polynomial k) P₀
  let d (i : Fin n) := RationalExpression.valuePoly (r i).denom (X : Polynomial k) P₀
  have hd (i : Fin n) : d i ≠ 0 := by
    intro h
    apply hdef i
    have he := RationalExpression.map_valuePoly (aeval u).toRingHom (r i).denom (X : Polynomial k) P₀
    change aeval u (d i) = _ at he
    simpa [h] using he.symm
  choose N T E J I₀ Z₀ hT hE hJ hI₀ hZ₀ using
    fun i => expression_certificate (A := a i) (hd i) B.gen hrat
  choose I hI using fun i => specializePoly_onto B (I₀ i)
  choose Z hZ using fun i => specializePoly_onto B (Z₀ i)
  let o : Output p n := ⟨M,S,H,N,T⟩
  have hev (f : Polynomial (Polynomial (ZMod p))) :
      specializePoly B.gen (RationalExpression.valuePoly f (X : Bi p) P) =
        RationalExpression.valuePoly f (X : Polynomial k) P₀ := by
    rw [RationalExpression.map_valuePoly, specializePoly_X,hP]
  have hg : specializePoly B.gen (g Q (X : Bi p)) = g Q X := by
    rw [g,map_sub,map_pow,specializePoly_X,g]
  have hw : Witnesses Q r o P W := by
    constructor
    · apply congr_mod_minpoly B
      change specializePoly B.gen (includeT S) = _
      simp only [map_mul,map_add,map_pow,map_sub,specializePoly_gen,specializePoly_include,hW,hg]
      change S.map (algebraMap (ZMod p) k) = (g Q X-C B.gen) *
        (C B.gen * H.map (algebraMap (ZMod p) k) + (W₀^p-W₀))
      exact hF.trans (congrArg ((g Q X-C B.gen)*·) (by linear_combination hW₀))
    · intro i
      refine ⟨hT i,E i,J i,hE i,hJ i,I i,Z i,?_,?_⟩
      · apply congr_mod_minpoly B
        rw [map_mul,hev,hI,specializePoly_include]
        exact hI₀ i
      · apply congr_mod_minpoly B
        simp only [map_mul,map_pow,map_sub,specializePoly_gen,specializePoly_include,hev,hZ]
        exact hZ₀ i
  have hvalid : Valid Q r o := ⟨rfl,P,W,hw⟩
  have hroot : primeEval B.gen o.minpoly = 0 := (primeEval_eq_aeval ..).trans (minpoly.aeval ..)
  have hneq : g Q u ≠ RatFunc.C B.gen := by
    intro e
    have h := congrArg height e
    rw [height_g _ hQ,height_C] at h
    exact (Nat.mul_ne_zero (by omega : Q ≠ 0) (fun hz => hu ((height_eq_zero_iff _).mp hz))) h
  refine ⟨o,B.gen,hvalid,hneq,generator_test hvalid hroot hneq,fun i => ⟨?_,?_⟩⟩
  · exact (map_ne_zero_iff _ (primeEval_injective hu)).mpr (hT i)
  · simpa only [hP] using (witnesses_specialize hw hu B.gen hroot i).2

end
end Fpt.CoefficientCertificates
