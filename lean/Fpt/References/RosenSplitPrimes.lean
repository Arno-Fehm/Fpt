import Fpt.References.RosenPrimeDivisors
import Fpt.References.RosenQuadraticReciprocity
import Mathlib.FieldTheory.PrimitiveElement
import Mathlib.FieldTheory.IsSepClosed
import Mathlib.FieldTheory.RatFunc.AsPolynomial
import Mathlib.RingTheory.Localization.Integral

/-! Simultaneous completely split primes for the auxiliary quadratic
extensions in Section 3.2. The proof uses a primitive element and
polynomial-value prime divisors, so here no density theorem is needed. -/
namespace Fpt.Rosen
noncomputable section
open Polynomial
open scoped nonZeroDivisors

private theorem clear_polynomial {k : Type*} [Field k] (p : Polynomial (RatFunc k)) :
    ∃ d : Polynomial k, d≠0 ∧ ∃ q : Polynomial (Polynomial k),
      q.map (algebraMap (Polynomial k) (RatFunc k))=
        C (algebraMap (Polynomial k) (RatFunc k) d)*p := by
  obtain ⟨d,hd,hq⟩ := IsLocalization.integerNormalization_spec (Polynomial k)⁰ p
  exact ⟨d,nonZeroDivisors.ne_zero hd,_,by rwa [Algebra.smul_def,Polynomial.algebraMap_apply] at hq⟩

private theorem cleared_identity {A K : Type*} [CommRing A] [Field K] (j : A →+* K)
    (inj : Function.Injective j) {d s e b : A} {g q h : Polynomial K} {G Q H : Polynomial A}
    (hG : G.map j = C (j d)*g) (hQ : Q.map j=C (j e)*q) (hH : H.map j=C (j s)*h)
    (rel : q^2-C (j b)=g*h) :
    C (d*s)*(Q^2-C (e^2*b))=C (e^2)*G*H := by
  apply map_injective j inj
  simp only [Polynomial.map_mul,Polynomial.map_sub,Polynomial.map_pow,map_C,hG,hQ,hH,map_mul,map_pow]
  linear_combination C (j d)*C (j s)*C (j e)^2*rel

/-- A common polynomial representation of all square roots over the
generic point specializes to square residues at infinitely many primes. -/
theorem square_prime_of_powerBasis {k ι E : Type*} [Field k] [Finite k] [Fintype ι]
    [Field E] [Algebra (RatFunc k) E] (pb : PowerBasis (RatFunc k) E)
    (b : ι → Polynomial k) (squares : ∀ i, ∃ y : E, y^2=algebraMap (RatFunc k) E
      (algebraMap (Polynomial k) (RatFunc k) (b i))) (bad : Polynomial k) (hb : bad≠0) :
    ∃ P : Polynomial k, P.Monic ∧ Irreducible P ∧ ¬P∣bad ∧ ∀ i, IsSquare (AdjoinRoot.mk P (b i)) := by
  classical
  let j := algebraMap (Polynomial k) (RatFunc k)
  let g := minpoly (RatFunc k) pb.gen
  choose y hy using squares
  choose q hq using (fun i => pb.exists_eq_aeval' (y i))
  have hdvd (i : ι) : g ∣ (q i)^2-C (j (b i)) := by
    apply minpoly.dvd
    rw [map_sub,map_pow,aeval_C,←hq,hy,sub_self]
  choose h hh using hdvd
  obtain ⟨d,dn,G,hG⟩ := clear_polynomial g
  choose e en Q hQ using (fun i => clear_polynomial (q i))
  choose s sn H hH using (fun i => clear_polynomial (h i))
  have gn : 0<G.natDegree := by
    have iinj : Function.Injective j := IsFractionRing.injective _ _
    have jd : j d≠0 := fun h => dn (iinj (h.trans j.map_zero.symm))
    have eq : G.map j=C (j d)*g := hG
    rw [←natDegree_map_eq_of_injective iinj,eq,natDegree_C_mul jd]
    exact minpoly.natDegree_pos pb.isIntegral_gen
  let avoid := bad*d*(∏ i, e i)*(∏ i, s i)
  have av : avoid≠0 := mul_ne_zero (mul_ne_zero (mul_ne_zero hb dn)
    (Finset.prod_ne_zero_iff.mpr fun i _ => en i)) (Finset.prod_ne_zero_iff.mpr fun i _ => sn i)
  obtain ⟨P,hm,hp,good,u,hu⟩ := root_mod_prime_avoiding G gn avoid av
  let := Fact.mk hp
  let R := AdjoinRoot.mk P
  have ok {x : Polynomial k} (hx : x∣avoid) : R x≠0 := fun hz => good ((AdjoinRoot.mk_eq_zero.mp hz).trans hx)
  have db : bad∣avoid := dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_right _ _) _) _
  have dd : d∣avoid := dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_left _ _) _) _
  have de (i : ι) : e i∣avoid := dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem _ (Finset.mem_univ i)) _) _
  have ds (i : ι) : s i∣avoid := dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem _ (Finset.mem_univ i)) _
  refine ⟨P,hm,hp,fun h => good (h.trans db),?_⟩
  intro i
  have identity := cleared_identity j (IsFractionRing.injective _ _) hG (hQ i) (hH i) (hh i)
  have evaluated := congrArg (fun z : Polynomial (Polynomial k) => R (z.eval u)) identity
  have ug : R (G.eval u)=0 := AdjoinRoot.mk_eq_zero.mpr hu
  simp only [eval_mul,eval_sub,eval_C,eval_pow,map_mul,map_sub,map_pow,ug,mul_zero,zero_mul] at evaluated
  have zeros := (mul_eq_zero.mp evaluated).resolve_left (mul_ne_zero (ok dd) (ok (ds i)))
  have he := sub_eq_zero.mp zeros
  refine ⟨R ((Q i).eval u) / R (e i),?_⟩
  change R (b i)=_
  rw [←pow_two,div_pow,he]
  field_simp [ok (de i)]

/-- At a prime avoiding an arbitrary finite set, every term of a finite
list of polynomials over a characteristic-three finite field is a square
in its residue field. -/
theorem simultaneous_square_prime {k ι : Type*} [Field k] [Finite k] [CharP k 3] [Fintype ι]
    (b : ι → Polynomial k) (bad : Polynomial k) (hb : bad≠0) :
    ∃ P : Polynomial k, P.Monic ∧ Irreducible P ∧ ¬P∣bad ∧ ∀ i, IsSquare (AdjoinRoot.mk P (b i)) := by
  classical
  let K := RatFunc k
  let Ω := SeparableClosure K
  let j := algebraMap (Polynomial k) K
  let : CharP Ω 3 := charP_of_injective_algebraMap (algebraMap K Ω).injective 3
  let : NeZero (2:Ω) := ⟨fun h => (by decide : ¬3∣2) ((CharP.cast_eq_zero_iff Ω 3 2).mp h)⟩
  choose z hz using (fun i => IsSepClosed.exists_pow_nat_eq (algebraMap K Ω (j (b i))) 2)
  let L := IntermediateField.adjoin K (Set.range z)
  let : FiniteDimensional K L := IntermediateField.finiteDimensional_adjoin
    (fun x _ => Algebra.IsSeparable.isIntegral K x)
  let pb := Field.powerBasisOfFiniteOfSeparable K L
  apply square_prime_of_powerBasis pb b _ bad hb
  intro i
  refine ⟨⟨z i,IntermediateField.subset_adjoin K _ ⟨i,rfl⟩⟩,?_⟩
  exact Subtype.ext (hz i)

/-- Splitting the constant quadratic extension forces even prime degree. -/
theorem even_degree_of_constant_square {k : Type*} [Field k] {a : k} (hn : ¬IsSquare a)
    {P : Polynomial k} [Fact (Irreducible P)] (hm : P.Monic)
    (hs : IsSquare (AdjoinRoot.mk P (C a))) : Even P.natDegree := by
  have : Module.Finite k (AdjoinRoot P) := (AdjoinRoot.powerBasis hm.ne_zero).finite
  have h : IsSquare ((algebraMap k (AdjoinRoot P)) a) := hs
  have norm := h.map (Algebra.norm k)
  rw [Algebra.norm_algebraMap] at norm
  change IsSquare (a ^ Module.finrank k (Polynomial k ⧸ Ideal.span {P})) at norm
  rw [finrank_quotient_span_eq_natDegree] at norm
  rcases Nat.even_or_odd P.natDegree with e|⟨m,hm'⟩
  · exact e
  exfalso
  apply hn
  obtain ⟨y,hy⟩ := norm
  have az : a≠0 := fun h => hn (h ▸ IsSquare.zero)
  have rel : y^2=(a^m)^2*a := by
    rw [pow_two,←hy,hm',mul_comm 2 m,pow_succ,pow_mul]
  refine ⟨y/a^m,?_⟩
  rw [←pow_two,div_pow,rel]
  field_simp [az]

/-- One monic prime of even degree realizes every auxiliary quadratic
splitting condition, away from all prescribed bad primes. Reciprocity
also gives a square residue of that generator at every prime in the list. -/
theorem even_split_prime {k ι : Type*} [Field k] [Finite k] [CharP k 3] [Fintype ι]
    (b : ι → Polynomial k) (hmonic : ∀ i, (b i).Monic) (hirr : ∀ i, Irreducible (b i))
    (bad : Polynomial k) (hb : bad≠0) :
    ∃ P : Polynomial k, P.Monic ∧ Irreducible P ∧ ¬P∣bad ∧ Even P.natDegree ∧
      ∀ i, ¬P∣b i ∧ IsSquare (AdjoinRoot.mk P (b i)) ∧ IsSquare (AdjoinRoot.mk (b i) P) := by
  classical
  let := Fintype.ofFinite k
  have hc : ringChar k≠2 := by rw [ringChar.eq k 3]; decide
  obtain ⟨a,ha⟩ := FiniteField.exists_nonsquare (F := k) hc
  let rad : Option ι → Polynomial k := fun v => v.elim (C a) b
  let avoid := bad*∏ i, b i
  have av : avoid≠0 := mul_ne_zero hb (Finset.prod_ne_zero_iff.mpr fun i _ => (hirr i).ne_zero)
  obtain ⟨P,pm,pi,pg,split⟩ := simultaneous_square_prime rad avoid av
  let := Fact.mk pi
  have even := even_degree_of_constant_square ha pm (split none)
  refine ⟨P,pm,pi,fun h => pg (h.trans (dvd_mul_right ..)),even,?_⟩
  intro i
  let := Fact.mk (hirr i)
  have hi : b i∣avoid := dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem _ (Finset.mem_univ i)) bad
  have square : IsSquare (AdjoinRoot.mk P (b i)) := split (some i)
  exact ⟨fun h => pg (h.trans hi),square,(polynomial_quadratic_reciprocity hc pm (hmonic i)
    (even.mul_right (b i).natDegree)).mp square⟩

end
end Fpt.Rosen
