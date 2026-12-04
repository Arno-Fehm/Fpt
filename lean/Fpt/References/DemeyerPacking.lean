import Fpt.References.DemeyerInterfaces
import Fpt.Section02.PackingConstruction

/-! An unconditional coefficient test in the polynomial ring itself.
Divisibility by powers of T and by T^M−1 detects equality once the
degrees are bounded. The numerical packing congruences are those of Pasten. -/
namespace Fpt.DemeyerNative
open Polynomial
noncomputable section
variable {p : ℕ} [hp : Fact p.Prime]

private def rescale (a : Fin 7 → ℕ) : Fin 7 → ℕ :=
  ![a 0,a 1,a 2,a 3,a 4,a 5,5*a 6]

private theorem packed_relation_re : REPred (fun a => Encoding.PackingRelation p 5 (rescale a)) := by
  let : Primcodable (ZMod p) := Primcodable.ofEquiv _ (Fintype.equivFin (ZMod p))
  have atI (i : Fin 7) : Primrec (fun a : Fin 7 → ℕ => a i) :=
    Primrec.fin_app.comp Primrec.id (Primrec.const i)
  have h : Primrec rescale := by
    apply Primrec.fin_curry.mpr
    apply Primrec₂.swap
    apply Primrec.fin_curry₁.mpr
    intro i
    fin_cases i <;> first | exact atI _ | exact Primrec.nat_mul.comp (Primrec.const 5) (atI 6)
  exact ((Encoding.packing_prim (p:=p) 5).comp h).computablePred.to_re

private def packed (H : EFormula (Fin 8)) (U B : EFormula (Fin 3)) : EFormula (Fin 3) :=
  let free := fun i : Fin 3 => (MvPolynomial.X (.inl i) : Term (Fin 3 ⊕ Fin 10))
  let w := fun i : Fin 10 => (MvPolynomial.X (.inr i) : Term (Fin 3 ⊕ Fin 10))
  let x := free 1
  let t := free 2
  let W := w 7
  ((H.call ![free 0,w 0,w 1,w 2,w 3,w 4,w 5,t]).conj <|
    (B.call ![x,w 4,t]).conj <| (B.call ![W,w 5,t]).conj <| (U.call ![w 6,w 1,t]).conj <|
    (EFormula.atom (w 6-W) ((w 2-1)*w 8)).conj
      (EFormula.atom (W-(1+w 3*x)) ((w 3)^2*w 9))).quantify

private theorem eval_vec_cons {α : Type} {K : Type*} [CommRing K] {n : ℕ} (v : α → K) (a : Term α) (b : Fin n → Term α) :
    (fun i => MvPolynomial.eval₂Hom (Int.castRingHom K) v (Matrix.vecCons a b i)) =
      Matrix.vecCons (MvPolynomial.eval₂Hom (Int.castRingHom K) v a)
        (fun i => MvPolynomial.eval₂Hom (Int.castRingHom K) v (b i)) := by
  funext i
  exact Fin.cases rfl (fun _ => rfl) i

private theorem eval_vec_nil {α : Type} {K : Type*} [CommRing K] (v : α → K) :
    (fun i => MvPolynomial.eval₂Hom (Int.castRingHom K) v ((![] : Fin 0 → Term α) i)) = ![] :=
  funext (fun i => i.elim0)

private theorem packed_iff {k : Type} [Field k] (H : EFormula (Fin 8)) (U B : EFormula (Fin 3))
    (c x t : Polynomial k) :
    (packed H U B).Realize ![c,x,t] ↔ ∃ cs n m b dx dw u w h j : Polynomial k,
      H.Realize (Fin.snoc ![c,cs,n,m,b,dx,dw] t) ∧
      B.Realize ![x,dx,t] ∧ B.Realize ![w,dw,t] ∧ U.Realize ![u,n,t] ∧
      u-w=(m-1)*h ∧ w-(1+b*x)=b^2*j := by
  simp only [packed,EFormula.realize_quantify,Fin.exists_fin_succ_pi,Fin.exists_fin_zero_pi,
    EFormula.realize_conj,EFormula.realize_atom,EFormula.realize_call,eval_vec_cons,
    eval_vec_nil]
  simp

private theorem degree_detects {k : Type*} [Field k] {A f g : Polynomial k}
    (hd : A ∣ f-g) (hf : f.natDegree<A.natDegree) (hg : g.natDegree<A.natDegree) : f=g := by
  by_contra hn
  have h := natDegree_le_of_dvd hd (sub_ne_zero.mpr hn)
  exact ((natDegree_sub_le f g).trans_lt (max_lt hf hg)).not_ge h

private theorem packed_value {k : Type} [Field k] [CharP k p] (a : Fin 7 → ℕ)
    (ha : Encoding.PackingRelation p 5 (rescale a)) (x w : Polynomial k)
    (hx : x.natDegree ≤ a 5) (hw : w.natDegree ≤ a 6)
    (h₁ : X^(a 3)-1 ∣ (1+X)^(a 2)-w)
    (h₂ : (X^(a 4))^2 ∣ w-(1+X^(a 4)*x)) :
    x = ((Encoding.decode p (a 0)).map (ZMod.castHom (dvd_refl p) k)).comp (X^(Pasten.lambda p)) := by
  let f := Encoding.decode p (a 0)
  let s := Encoding.decode p (a 1)
  let j := ZMod.castHom (dvd_refl p) k
  let L := Pasten.lambda p
  let y := (f.map j).comp (X^L)
  have hrel : (¬p ∣ a 3) ∧ 0<a 3 ∧ 0<a 4 ∧
      (X^(a 3)-1 ∣ (1+X)^(a 2)-s) ∧ (X^(2*a 4) ∣ s-(1+X^(a 4)*f.comp (X^L))) ∧
      a 5+5*L*f.natDegree<a 4*(5-4) ∧ 5*a 6+5*s.natDegree<5*(a 3-4) := ha
  obtain ⟨_,hm,_,hd₁,hd₂,hs₁,hs₂⟩ := hrel
  have div₁ : X^(a 3)-1 ∣ (1+X)^(a 2)-s.map j := by
    simpa using Polynomial.map_dvd j hd₁
  have div₂ : (X^(a 4))^2 ∣ s.map j-(1+X^(a 4)*y) := by
    simpa [y,Polynomial.map_comp,pow_mul,Nat.mul_comm 2 (a 4)] using Polynomial.map_dvd j hd₂
  have hwe : w=s.map j := by
    apply degree_detects (A := X^(a 3)-1)
    · convert dvd_sub div₁ h₁ using 1
      ring
    · rw [show (1 : Polynomial k) = C 1 from (map_one C).symm,natDegree_X_pow_sub_C]
      omega
    · rw [natDegree_map,show (1 : Polynomial k) = C 1 from (map_one C).symm,natDegree_X_pow_sub_C]
      omega
  rw [hwe] at h₂
  have hxy : X^(a 4) ∣ x-y := by
    apply (mul_dvd_mul_iff_left (pow_ne_zero (a 4) (X_ne_zero (R:=k)))).mp
    rw [← pow_two]
    convert dvd_sub div₂ h₂ using 1
    ring
  have hl : 0 < L := pow_pos (Pasten.rho_prime p).pos _
  have hdeg : y.natDegree = f.natDegree * L := by simp [y,natDegree_comp]
  have hy : f.natDegree*L ≤ 5*L*f.natDegree := by nlinarith
  apply degree_detects hxy
  · rw [natDegree_X_pow]
    omega
  · rw [hdeg,natDegree_X_pow]
    omega

/-- The code graph for f(T^λ), over every finite coefficient extension. -/
theorem packed_evaluation_of_interfaces (hnum : Numerical p) {U B : EFormula (Fin 3)}
    (hU : PowersOfOneAdd p U) (hB : DegreeBounds p B) :
    ∃ E : EFormula (Fin 3), ∀ (k : Type) [Field k] [Finite k] [CharP k p]
      (a : ℕ) (x : Polynomial k), E.Realize ![X^a,x,X] ↔
        x=((Encoding.decode p a).map (ZMod.castHom (dvd_refl p) k)).comp (X^(Pasten.lambda p)) := by
  obtain ⟨H,hH⟩ := hnum _ (packed_relation_re (p:=p))
  refine ⟨packed H U B,?_⟩
  intro k _ _ _ a x
  rw [packed_iff]
  constructor
  · rintro ⟨cs,n,m,b,dx,dw,u,w,h,j,ht,hx,hw,hu,e₁,e₂⟩
    obtain ⟨v,hv,hrel⟩ := (hH k _).mp ht
    have ev (i : Fin 7) := hv i
    have ea : a=v 0 := by simpa using congrArg Polynomial.natDegree (ev 0)
    have en : n=X^(v 2) := ev 2
    obtain ⟨n',hn',rfl⟩ := (hU k u n).mp hu
    have ee : n'=v 2 := by simpa using congrArg Polynomial.natDegree (hn'.symm.trans en)
    have eM : m=X^(v 3) := ev 3
    have eβ : b=X^(v 4) := ev 4
    have eX : dx=X^(v 5) := ev 5
    have eW : dw=X^(v 6) := ev 6
    rw [ee,eM] at e₁
    rw [eβ] at e₂
    rw [eX] at hx
    rw [eW] at hw
    rw [ea]
    exact packed_value v hrel x w (hB.sound k x _ hx) (hB.sound k w _ hw) ⟨h,e₁⟩ ⟨j,e₂⟩
  · intro hx
    let i := ZMod.castHom (dvd_refl p) k
    let f := Encoding.decode p a
    obtain ⟨D,hD⟩ := hB.complete k x
    obtain ⟨β,s,choose⟩ := Encoding.packing_choices (p:=p) (le_refl 5) f D
    let w := s.map i
    obtain ⟨D',hD'⟩ := hB.complete k w
    obtain ⟨n,m,hrel⟩ := choose (5*D')
    let v : Fin 7 → ℕ := ![a,Encoding.code s,n,m,β,D,D']
    have hr : Encoding.PackingRelation p 5 (rescale v) := by simpa [rescale,v,f] using hrel
    have hn := (hH k (fun j => (X : Polynomial k)^(v j))).mpr ⟨v,fun _ => rfl,hr⟩
    have hr' : (¬p ∣ m) ∧ 0<m ∧ 0<β ∧
      (X^m-1 ∣ (1+X)^n-s) ∧ (X^(2*β) ∣ s-(1+X^β*f.comp (X^(Pasten.lambda p)))) ∧
      D+5*Pasten.lambda p*f.natDegree<β*(5-4) ∧ 5*D'+5*s.natDegree<5*(m-4) := by
      simpa [Encoding.PackingRelation] using hrel
    obtain ⟨_,_,_,ha,hb,_⟩ := hr'
    have h₁ : X^m-1 ∣ (1+X)^n-w := by simpa [w] using Polynomial.map_dvd i ha
    have h₂ : ((X : Polynomial k)^β)^2 ∣ w-(1+X^β*x) := by
      simpa [hx,w,f,i,Polynomial.map_comp,pow_mul,Nat.mul_comm 2 β] using Polynomial.map_dvd i hb
    obtain ⟨h,eh⟩ := h₁
    obtain ⟨j,ej⟩ := h₂
    refine ⟨X^(Encoding.code s),X^n,X^m,X^β,X^D,X^D',(1+X)^n,w,h,j,?_,hD,hD',
      (hU k _ _).mpr ⟨n,rfl,rfl⟩,eh,ej⟩
    convert hn using 2
    funext j
    fin_cases j <;> rfl

end
end Fpt.DemeyerNative
