import Fpt.References.DemeyerInterfaces
import Fpt.References.PPVNamedFrobenius
import Fpt.References.MatiyasevichRobinsonDavisPutnam
import Fpt.Section02.Arithmetic
import Fpt.Section02.CoefficientExpansion

/-! Numerical codes inside κ[T], independently of the definability of κ[T]
in κ(t). A degree bound comes from two coinciding powers in κ[T]/(f).
For canonical T^n, ordinary (1+T)^n is recovered modulo T^K−(1+T). -/

namespace Fpt.DemeyerNative
noncomputable section
open Polynomial
variable {p : ℕ} [hp : Fact p.Prime]

private def monomialFormula (B : EFormula (Fin 3)) : BinaryFormula :=
  let x : Term (Fin 2 ⊕ Fin 3) := MvPolynomial.X (.inl 0)
  let t : Term (Fin 2 ⊕ Fin 3) := MvPolynomial.X (.inl 1)
  let w (i : Fin 3) : Term (Fin 2 ⊕ Fin 3) := MvPolynomial.X (.inr i)
  ((B.call ![t,w 0,t]).conj ((EFormula.neAtom (w 0) 0).conj
    ((EFormula.atom (w 0) (x*w 1)).conj (EFormula.atom (x-1) ((t-1)*w 2))))).quantify

private theorem monomialFormula_iff {k : Type} [Field k] [Finite k] [CharP k p]
    {B : EFormula (Fin 3)} (hB : PPV.PolynomialRing.PolynomialFrobenius p B) (x : Polynomial k) :
    (monomialFormula B).Holds x X ↔ ∃ n : ℕ, x=X^n := by
  change (monomialFormula B).Realize ![x,X] ↔ _
  simp only [monomialFormula,EFormula.realize_quantify,EFormula.realize_conj,EFormula.realize_neAtom,
    EFormula.realize_atom,realize_triple,MvPolynomial.eval₂Hom_X',Sum.elim_inl,Sum.elim_inr,
    Matrix.cons_val_zero,Matrix.cons_val_one,map_zero,map_one,map_mul,map_sub]
  constructor
  · rintro ⟨w,hF,hne,he,hn⟩
    have hx : ∃ m : ℕ, x ∣ X^m := by
      rcases (hB k X (w 0) X_ne_zero hne).mp hF with ⟨j,h⟩|⟨j,h⟩
      · exact ⟨p^j,h ▸ ⟨w 1,he⟩⟩
      · refine ⟨1,?_⟩
        rw [pow_one,h]
        exact dvd_trans ⟨w 1,he⟩ (dvd_pow_self _ (pow_ne_zero j hp.out.ne_zero))
    obtain ⟨m,hm⟩ := hx
    obtain ⟨n,_,hassoc⟩ := (dvd_prime_pow (Polynomial.irreducible_X (R := k)).prime m).mp hm
    obtain ⟨u,hu⟩ := hassoc.symm
    obtain ⟨c,_,hc⟩ := Polynomial.isUnit_iff.mp u.isUnit
    have hx' := congrArg (Polynomial.eval (1 : k)) hn
    have hc' := congrArg (Polynomial.eval (1 : k)) hu
    simp [←hc,sub_eq_zero] at hx' hc'
    exact ⟨n,by simpa [←hc,hc',hx'] using hu.symm⟩
  · rintro ⟨n,rfl⟩
    let m := p^n
    have hmn : n≤m := (Nat.lt_pow_self hp.out.one_lt).le
    obtain ⟨u,hu⟩ := pow_dvd_pow (X : Polynomial k) hmn
    obtain ⟨v,hv⟩ := sub_one_dvd_pow_sub_one (X : Polynomial k) n
    exact ⟨![X^m,u,v],(hB k _ _ X_ne_zero (pow_ne_zero _ X_ne_zero)).mpr (Or.inl ⟨n,rfl⟩),pow_ne_zero _ X_ne_zero,hu,hv⟩

/-- Every recursively enumerable numerical predicate is realizable on the
literal monomials T^n in every finite constant field of characteristic p. -/
theorem numerical (p : ℕ) [hp : Fact p.Prime] : Numerical p := by
  intro m R hR
  obtain ⟨B,hB⟩ := PPV.PolynomialRing.exists_polynomialFrobenius p
  obtain ⟨θ,hθ⟩ := DPRM.positive_of_dioph ((Hilbert10.dioph_iff_rePred R).mpr hR)
  let t : Term (Fin (m+1)) := MvPolynomial.X (Fin.last m)
  let x (j : Fin m) : Term (Fin (m+1)) := MvPolynomial.X j.castSucc
  let A := PPV.PolynomialRing.translate B θ
  let τ := Sum.elim x (fun _ : Fin 1 => t)
  let G := Arithmetic.allFin m (fun i => (monomialFormula B).call ![x i,t])
  refine ⟨G.conj (A.call τ),?_⟩
  intro k _ _ _ v
  let env : Fin (m+1) → Polynomial k := Fin.snoc v X
  have he : (fun j => MvPolynomial.eval₂Hom (Int.castRingHom (Polynomial k)) env (τ j)) =
      Sum.elim v (fun _ : Fin 1 => X) := by
    funext j; cases j <;> simp [τ,x,t,env]
  have hg : G.Realize env ↔ ∀ j, ∃ n : ℕ, v j = X^n := by
    simp only [G,Arithmetic.realize_allFin,realize_pair,x,t,MvPolynomial.eval₂Hom_X',env,
      Fin.snoc_castSucc,Fin.snoc_last,monomialFormula_iff hB]
  change (G.conj (A.call τ)).Realize env ↔ _
  rw [EFormula.realize_conj,hg,EFormula.realize_call,he]
  constructor
  · rintro ⟨h,hr⟩
    choose a ha using h
    have hv (j : Fin m) : v j≠0 := ha j ▸ pow_ne_zero _ X_ne_zero
    have ht := (PPV.PolynomialRing.translate_iff B hB θ v hv).mp hr
    have e : PPV.PolynomialRing.ord ∘ v = a := funext (fun j => by simp [ha j,PPV.PolynomialRing.ord_X_pow])
    exact ⟨a,ha,(hθ p hp.out.one_lt a).mp (e ▸ ht)⟩
  · rintro ⟨a,ha,hr⟩
    have hv (j : Fin m) : v j≠0 := ha j ▸ pow_ne_zero _ X_ne_zero
    refine ⟨fun j => ⟨a j,ha j⟩,(PPV.PolynomialRing.translate_iff B hB θ v hv).mpr ?_⟩
    have e : PPV.PolynomialRing.ord ∘ v = a := funext (fun j => by simp [ha j,PPV.PolynomialRing.ord_X_pow])
    rw [e]
    exact (hθ p hp.out.one_lt a).mpr hr

private def boundFormula (H : EFormula (Fin 3)) : EFormula (Fin 3) :=
  let f (i : Fin 3) : Term (Fin 3 ⊕ Fin 2) := MvPolynomial.X (.inl i)
  let w (i : Fin 2) : Term (Fin 3 ⊕ Fin 2) := MvPolynomial.X (.inr i)
  ((H.call ![w 0,f 1,f 2]).conj ((EFormula.atom (f 0) 0).disj
    (EFormula.atom (f 1-w 0) (f 0*w 1)))).quantify

private theorem boundFormula_iff {k : Type} [Field k] (H : EFormula (Fin 3)) (x z : Polynomial k) :
    (boundFormula H).Realize ![x,z,X] ↔ ∃ a : Polynomial k, H.Realize ![a,z,X] ∧ (x=0 ∨ x ∣ z-a) := by
  simp only [boundFormula,EFormula.realize_quantify,EFormula.realize_conj,EFormula.realize_disj,EFormula.realize_atom,
    realize_triple,MvPolynomial.eval₂Hom_X',Sum.elim_inl,Sum.elim_inr,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,
    map_zero,map_sub,map_mul]
  constructor
  · rintro ⟨w,h,h'|h'⟩
    · exact ⟨w 0,h,Or.inl h'⟩
    · exact ⟨w 0,h,Or.inr ⟨w 1,h'⟩⟩
  · rintro ⟨a,h,h'|⟨b,hb⟩⟩
    · exact ⟨![a,0],h,Or.inl h'⟩
    · exact ⟨![a,b],h,Or.inr hb⟩

private theorem vanishing_difference {k : Type} [Field k] [Finite k] (x : Polynomial k) (hx : x≠0) :
    ∃ n D : ℕ, n<D ∧ x ∣ X^D-X^n := by
  let : Finite (AdjoinRoot x) := Finite.of_equiv _ (AdjoinRoot.powerBasisAux hx).equivFun.symm.toEquiv
  obtain ⟨n,D,hne,he⟩ := Finite.exists_ne_map_eq_of_infinite (fun i : ℕ => AdjoinRoot.root x ^ i)
  rcases lt_or_gt_of_ne hne with h|h
  · exact ⟨n,D,h,AdjoinRoot.mk_eq_zero.mp (by simp [AdjoinRoot.mk_X,he])⟩
  · exact ⟨D,n,h,AdjoinRoot.mk_eq_zero.mp (by simp [AdjoinRoot.mk_X,he])⟩

theorem degree_bound (p : ℕ) [Fact p.Prime] : ∃ B, DegreeBounds p B := by
  have hr : PrimrecPred (fun z : Fin 2 → ℕ => z 0<z 1) :=
    Primrec.nat_lt.comp (Primrec.fin_app.comp Primrec.id (Primrec.const 0)) (Primrec.fin_app.comp Primrec.id (Primrec.const 1))
  obtain ⟨H,hH⟩ := numerical p _ hr.computablePred.to_re
  have hh {k : Type} [Field k] [Finite k] [CharP k p] (x y : Polynomial k) : H.Realize ![x,y,X] ↔
      ∃ n D : ℕ, x=X^n ∧ y=X^D ∧ n<D := by
    have he : Fin.snoc ![x,y] (X : Polynomial k) = ![x,y,X] := by funext j; fin_cases j <;> rfl
    rw [←he,hH]
    constructor
    · rintro ⟨a,ha,hr⟩; exact ⟨a 0,a 1,ha 0,ha 1,hr⟩
    · rintro ⟨n,D,rfl,rfl,h⟩; exact ⟨![n,D],fun i => by fin_cases i <;> rfl,h⟩
  refine ⟨boundFormula H,⟨?_,?_⟩⟩
  · intro k _ _ _ x D h
    obtain ⟨z,hz,h0|hx⟩ := (boundFormula_iff H x _).mp h
    · simp [h0]
    · obtain ⟨a,b,rfl,he,hab⟩ := (hh ..).mp hz
      have hb : D=b := by simpa using congrArg Polynomial.natDegree he
      subst b
      have hd : (X^D-X^a : Polynomial k).natDegree=D := by
        rw [natDegree_sub_eq_left_of_natDegree_lt (by simpa using hab),natDegree_X_pow]
      have hn : (X^D-X^a : Polynomial k)≠0 := fun he => by simp [he] at hd; omega
      exact hd ▸ natDegree_le_of_dvd hx hn
  · intro k _ _ _ x
    by_cases hx : x=0
    · exact ⟨1,(boundFormula_iff ..).mpr ⟨1,(hh ..).mpr ⟨0,1,by simp,by simp,by decide⟩,Or.inl hx⟩⟩
    · obtain ⟨a,D,ha,hdiv⟩ := vanishing_difference x hx
      exact ⟨D,(boundFormula_iff ..).mpr ⟨X^a,(hh ..).mpr ⟨a,D,rfl,rfl,ha⟩,Or.inr hdiv⟩⟩

private def powerFormula (B : EFormula (Fin 3)) (H : EFormula (Fin 5)) : EFormula (Fin 3) :=
  let f (i : Fin 3) : Term (Fin 3 ⊕ Fin 4) := MvPolynomial.X (.inl i)
  let w (i : Fin 4) : Term (Fin 3 ⊕ Fin 4) := MvPolynomial.X (.inr i)
  ((H.call ![f 1,w 0,w 1,w 2,f 2]).conj ((B.call ![f 0,w 0,f 2]).conj
    (EFormula.atom ((w 1-(1+f 2))*w 3) (w 2-f 0)))).quantify

private theorem powerFormula_iff {k : Type} [Field k] (B : EFormula (Fin 3)) (H : EFormula (Fin 5))
    (x z : Polynomial k) : (powerFormula B H).Realize ![x,z,X] ↔
    ∃ d K w : Polynomial k, H.Realize ![z,d,K,w,X] ∧ B.Realize ![x,d,X] ∧ K-(1+X) ∣ w-x := by
  let f (i : Fin 3) : Term (Fin 3 ⊕ Fin 4) := MvPolynomial.X (.inl i)
  let w (i : Fin 4) : Term (Fin 3 ⊕ Fin 4) := MvPolynomial.X (.inr i)
  have hcall (v : Fin 4 → Polynomial k) :
      (H.call ![f 1,w 0,w 1,w 2,f 2]).Realize (Sum.elim ![x,z,X] v) ↔ H.Realize ![z,v 0,v 1,v 2,X] := by
    rw [EFormula.realize_call]
    apply iff_of_eq
    apply congrArg H.Realize
    funext j; fin_cases j <;> simp [f,w]
  change (_ : EFormula (Fin 3 ⊕ Fin 4)).quantify.Realize _ ↔ _
  rw [EFormula.realize_quantify]
  change (∃ v : Fin 4 → Polynomial k, ((H.call ![f 1,w 0,w 1,w 2,f 2]).conj _).Realize _) ↔ _
  simp only [EFormula.realize_conj,hcall,realize_triple,EFormula.realize_atom,MvPolynomial.eval₂Hom_X',Sum.elim_inl,Sum.elim_inr,
    Matrix.cons_val_zero,Matrix.cons_val_two,Matrix.head_cons,Matrix.tail_cons,map_one,map_add,map_sub,map_mul]
  constructor
  · rintro ⟨v,h,hh,he⟩
    exact ⟨v 0,v 1,v 2,h,hh,v 3,he.symm⟩
  · rintro ⟨d,K,v,h,hh,a,he⟩
    exact ⟨![d,K,v,a],h,hh,he.symm⟩

private def sizes (a : Fin 4 → ℕ) : Prop := 1<a 2 ∧ a 1<a 2 ∧ a 0<a 2 ∧ a 3=a 2*a 0

private theorem sizes_re : REPred sizes := by
  have pr (j : Fin 4) : Primrec (fun v : Fin 4 → ℕ => v j) := Primrec.fin_app.comp Primrec.id (Primrec.const j)
  have h : PrimrecPred sizes := (Primrec.nat_lt.comp (Primrec.const 1) (pr 2)).and
    ((Primrec.nat_lt.comp (pr 1) (pr 2)).and ((Primrec.nat_lt.comp (pr 0) (pr 2)).and
      (Primrec.eq.comp (pr 3) (Primrec.nat_mul.comp (pr 2) (pr 0)))))
  exact h.computablePred.to_re

private theorem size_iff {k : Type} [Field k] {H : EFormula (Fin 5)}
    (hH : ∀ v : Fin 4 → Polynomial k, H.Realize (Fin.snoc v X) ↔
      ∃ a, (∀ j, v j=X^(a j)) ∧ sizes a) (z d K w : Polynomial k) :
    H.Realize ![z,d,K,w,X] ↔ ∃ n D m : ℕ, z=X^n ∧ d=X^D ∧ K=X^m ∧ w=X^(m*n) ∧ 1<m ∧ D<m ∧ n<m := by
  have hv : Fin.snoc ![z,d,K,w] (X : Polynomial k) = ![z,d,K,w,X] := by funext j; fin_cases j <;> rfl
  rw [←hv,hH]
  constructor
  · rintro ⟨a,ha,h1,hD,hn,he⟩
    exact ⟨a 0,a 1,a 2,ha 0,ha 1,ha 2,he ▸ ha 3,h1,hD,hn⟩
  · rintro ⟨n,D,m,rfl,rfl,rfl,rfl,h1,hD,hn⟩
    exact ⟨![n,D,m,m*n],fun j => by fin_cases j <;> rfl,h1,hD,hn,rfl⟩

private theorem power_mod {k : Type} [Field k] (n m : ℕ) :
    (X^m-(1+X) : Polynomial k) ∣ X^(m*n)-(1+X)^n := by
  rw [pow_mul]
  exact sub_dvd_pow_sub_pow _ _ n

private theorem identify_power {k : Type} [Field k] {x : Polynomial k} {n D m : ℕ}
    (hdeg : x.natDegree≤D) (hm : 1<m) (hD : D<m) (hn : n<m)
    (hx : X^m-(1+X) ∣ X^(m*n)-x) : x=(1+X)^n := by
  have hlin : (1+X : Polynomial k).natDegree = 1 := by simp
  have hd : (X^m-(1+X) : Polynomial k).natDegree=m := by
    rw [natDegree_sub_eq_left_of_natDegree_lt (by simpa [hlin] using hm),natDegree_X_pow]
  have h := dvd_sub (power_mod (k := k) n m) hx
  have he : X^(m*n)-(1+X)^n-(X^(m*n)-x) = x-(1+X)^n := by ring
  rw [he] at h
  by_contra hne
  have hu := natDegree_le_of_dvd h (sub_ne_zero.mpr hne)
  have hs := natDegree_sub_le x ((1+X)^n)
  rw [hd] at hu
  have hlin' : ((1+X : Polynomial k)^n).natDegree=n := by simp [hlin]
  rw [hlin'] at hs
  omega

/-- To recover ordinary powers, reduce T^(m*n) modulo T^m−(1+T)
for m exceeding both degrees. -/
theorem pow_one_add (p : ℕ) [Fact p.Prime] : ∃ U, PowersOfOneAdd p U := by
  obtain ⟨B,hB⟩ := degree_bound p
  obtain ⟨H,hH⟩ := numerical p sizes sizes_re
  refine ⟨powerFormula B H,?_⟩
  intro k _ _ _ x z
  rw [powerFormula_iff]
  constructor
  · rintro ⟨d,K,w,h,hd,hm⟩
    obtain ⟨n,D,m,hz,rfl,rfl,rfl,h1,hD,hn⟩ := (size_iff (hH k) ..).mp h
    exact ⟨n,hz,identify_power (hB.sound k _ _ hd) h1 hD hn hm⟩
  · rintro ⟨n,rfl,rfl⟩
    obtain ⟨D,hD⟩ := hB.complete k ((1+X)^n)
    let m := max 1 (max D n)+1
    have hm₁ : 1<m := by omega
    have hmD : D<m := by omega
    have hmn : n<m := by omega
    exact ⟨X^D,X^m,X^(m*n),(size_iff (hH k) ..).mpr ⟨n,D,m,rfl,rfl,rfl,rfl,hm₁,hmD,hmn⟩,hD,power_mod n m⟩

end
end Fpt.DemeyerNative
