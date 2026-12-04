import Fpt.Section02.Arithmetic
import Fpt.Section02.Height
import Fpt.Section02.FrobGeometry
import Fpt.References.ProjectiveLinePlaces
import Fpt.References.DPRM

/-! The arithmetic translation instantiated in the original rational
function field, including the field-valued height certificate. -/

namespace Fpt.Arithmetic
open MvPolynomial
noncomputable section
variable {p ℓ Q : ℕ} [hp : Fact p.Prime] {Φ : BinaryFormula} {F : EFormula (Fin 3)}
variable {k : Type} [Field k] [Finite k] [CharP k p]

def depthTest (p ℓ Q : ℕ) (Φ : BinaryFormula) (F : EFormula (Fin 3)) :=
  depthFormula p ℓ Q Φ F (constantsFormula p F)
def domain (p ℓ Q : ℕ) (Φ : BinaryFormula) (F : EFormula (Fin 3)) :=
  numberDomain ℓ Q Φ (depthTest p ℓ Q Φ F)
def interpreted {n : ℕ} (p ℓ Q : ℕ) (Φ : BinaryFormula) (F : EFormula (Fin 3))
    (θ : PPV.PositiveFormula (Fin n)) :=
  lastParameter (translate Q F (domain p ℓ Q Φ F) θ)

theorem depthTest_iff (hQp : IsPower p Q) (hQ : 1<Q) (hF : IsDirectedFrob p F)
    (x u : RatFunc k) : (depthTest p ℓ Q Φ F).Holds x u ↔ DepthGuard p ℓ Q Φ x u :=
  depthFormula_iff hQp hQ hF (definesConstants_of_directed hF) x u

/-- A marked place comes with a Frobenius root of the parameter and its
correct normalization. The height estimate does not enter this definition. -/
structure Marked (p Q : ℕ) (u : RatFunc k) (d : ℕ) (P : Place k) : Prop where
  root : HasRootAtDepth p u d
  regular : P.Regular u
  value : P.val (g Q u) = WithZero.exp (-(p^d : ℕ) : ℤ)
  separating : ∃ w : RatFunc k, w^(p^d)=u ∧ ¬ HasRootAtDepth p w 1

theorem exists_marked {u : RatFunc k} (hu : ¬ IsConstant u) (hQp : IsPower p Q) (hQ : 5≤Q) :
    ∃ (d : ℕ) (P : Place k), Marked p Q u d P := by
  obtain ⟨d,u₀,hr,_,hsep⟩ := separating_root (p := p) hu
  obtain ⟨P,hreg,_,hval⟩ := exists_regular_pole_asH0 hQp hQ hr hsep
  refine ⟨d,P,⟨u₀,hr⟩,hreg,?_,u₀,hr,hsep⟩
  have h := congrArg Inv.inv hval
  simpa [asH0,one_div,map_inv₀,← WithZero.exp_neg] using h

omit [Finite k] [CharP k p] in
theorem Marked.injective {u : RatFunc k} {d : ℕ} {P : Place k}
    (h : Marked p Q u d P) : Function.Injective (fun n : ℕ => P.val (g Q u)^n) := by
  apply pow_right_injective₀
  · rw [h.value]
    exact WithZero.exp_pos
  · intro he
    rw [h.value,WithZero.exp_eq_one] at he
    have hpos := pow_pos hp.out.pos d
    omega

theorem domain_canonical (hΦ : IsPolePredicate p ℓ Φ) (hQp : IsPower p Q) (hQ : 1<Q)
    (hF : IsDirectedFrob p F) {u : RatFunc k} (hu : ¬IsConstant u) (n : ℕ) :
    (domain p ℓ Q Φ F).Holds ((g Q u)^n) u := by
  apply numberDomain_canonical hΦ hQ hu _ n
  exact fun x hx => (depthTest_iff hQp hQ hF x u).mpr (depthGuard_of_primePolyRing hΦ hQ hx)

theorem domain_decode (hΦ : IsPolePredicate p ℓ Φ) (hQp : IsPower p Q) (hQ : 25≤Q)
    (hF : IsDirectedFrob p F) {u z : RatFunc k} (hu : ¬IsConstant u) {d : ℕ} {P : Place k}
    (mark : Marked p Q u d P) (hz : (domain p ℓ Q Φ F).Holds z u) :
    ∃ n : ℕ, P.val z = P.val (g Q u)^n := by
  apply numberDomain_decode hΦ P mark.regular mark.value _ hz
  intro hD
  exact depthGuard_implies_root hΦ hQp hQ hu mark.root
    ((depthTest_iff hQp (by omega) hF z u).mp hD)

/-- Proposition 2.18(a) for the interpreted formula with all field
and syntactic data specified. -/
theorem interpreted_sound {n : ℕ} (hΦ : IsPolePredicate p ℓ Φ) (hQp : IsPower p Q)
    (hQ : 25≤Q) (hF : IsDirectedFrob p F) (θ : PPV.PositiveFormula (Fin n))
    (v : Fin (n+1) → RatFunc k) (hu : ¬IsConstant (v (Fin.last n)))
    {d : ℕ} {P : Place k} (mark : Marked p Q (v (Fin.last n)) d P)
    (h : (interpreted p ℓ Q Φ F θ).Realize v) :
    ∃ a : Fin n → ℕ, (∀ i, P.val (v i.castSucc) = P.val (g Q (v (Fin.last n)))^(a i)) ∧
      θ.Realize p a := by
  have ht := (realize_lastParameter ..).mp h
  obtain ⟨_,⟨hdom,_⟩,_⟩ := (realize_translate ..).mp ht
  choose a ha using fun i => domain_decode hΦ hQp hQ hF hu mark (hdom i)
  refine ⟨a,ha,translate_sound F _ θ _ P.val _ a ha
    (fun _ hb => domain_decode hΦ hQp hQ hF hu mark hb) ?_ mark.injective ht⟩
  exact fun x y h => (hF.nonconstant k x y _ hu).mp h

theorem interpreted_complete {n : ℕ} (hΦ : IsPolePredicate p ℓ Φ) (hQp : IsPower p Q)
    (hQ : 1<Q) (hF : IsDirectedFrob p F) (θ : PPV.PositiveFormula (Fin n))
    (u : RatFunc k) (hu : ¬IsConstant u) (a : Fin n → ℕ) (hθ : θ.Realize p a) :
    (interpreted p ℓ Q Φ F θ).Realize (Fin.snoc (fun i => (g Q u)^(a i)) u) := by
  apply (realize_lastParameter ..).mpr
  simp only [Fin.snoc_castSucc,Fin.snoc_last]
  refine translate_complete F _ θ _ _ (domain_canonical hΦ hQp hQ hF hu) ?_ hθ
  exact fun x j => (hF.nonconstant k x _ u hu).mpr ⟨j,rfl⟩

/-- The field-valued bound in the corollary following the translation.
The last witness represents the quotient appearing in the pole test. -/
def bound (p ℓ Q : ℕ) (Φ D N : BinaryFormula) (F : EFormula (Fin 3)) : EFormula (Fin 3) :=
  let free := fun i : Fin 3 => (X (.inl i) : Term (Fin 3 ⊕ Fin 4))
  let w := fun i : Fin 4 => (X (.inr i) : Term (Fin 3 ⊕ Fin 4))
  let x := free 0
  let u := free 1
  let c := free 2
  let U := w 0
  let W := w 1
  let r := w 2
  let t := w 3
  let B₀ := x^p+u
  ((N.call ![c,u]).conj ((D.call ![x,u]).conj ((F.call ![u^Q,U,u]).conj
    ((F.call ![U-u,W,u]).conj ((EFormula.neAtom W 0).conj ((N.call ![r,u]).conj
      ((EFormula.atom c ((U^Q-U)*r)).conj ((EFormula.atom (t*(B₀^Q-B₀)) (W^ℓ)).conj
        (Φ.call ![t,u]))))))))).quantify

theorem bound_iff {K : Type*} [Field K] (p ℓ Q : ℕ) (Φ D N : BinaryFormula)
    (F : EFormula (Fin 3)) (x u c : K) :
    (bound p ℓ Q Φ D N F).Realize ![x,u,c] ↔ ∃ U W r t : K,
    N.Holds c u ∧ D.Holds x u ∧ F.Realize ![u^Q,U,u] ∧ F.Realize ![U-u,W,u] ∧ W≠0 ∧
    N.Holds r u ∧ c=g Q U*r ∧ t*g Q (x^p+u)=W^ℓ ∧ Φ.Holds t u := by
  unfold bound
  simp only [EFormula.realize_quantify,Fin.exists_fin_succ_pi,Fin.exists_fin_zero_pi,
    EFormula.realize_conj,EFormula.realize_neAtom,EFormula.realize_atom,realize_pair,realize_triple]
  simp [g]

def heightTest (p ℓ Q : ℕ) (Φ : BinaryFormula) (F : EFormula (Fin 3)) :=
  bound p ℓ Q Φ (depthTest p ℓ Q Φ F) (domain p ℓ Q Φ F) F

theorem heightTest_sound (hΦ : IsPolePredicate p ℓ Φ) (hQp : IsPower p Q) (hQ : 25≤Q)
    (hF : IsDirectedFrob p F) {x u c : RatFunc k} (hu : ¬IsConstant u) {d C : ℕ} {P : Place k}
    (mark : Marked p Q u d P) (hc : P.val c=P.val (g Q u)^C)
    (h : (heightTest p ℓ Q Φ F).Realize ![x,u,c]) :
    (domain p ℓ Q Φ F).Holds c u ∧ HeightBound p ℓ Q Φ C x u := by
  obtain ⟨U,W,r,t,hN,hD,hU,hW,hW₀,hr,he,ht,hpole⟩ := (bound_iff ..).mp h
  obtain ⟨i,hi⟩ := (hF.nonconstant k _ _ _ hu).mp hU
  obtain ⟨j,hj⟩ := (hF.nonconstant k _ _ _ hu).mp hW
  obtain ⟨s,hs⟩ := hQp
  have hQp : IsPower p Q := ⟨s,hs⟩
  let a := s+i
  have hU' : U=u^(p^a) := by simpa [a,hs,pow_add,pow_mul] using hi
  have hW' : W=(g (p^a) u)^(p^j) := by simpa [g,hU'] using hj
  obtain ⟨r₀,hr₀⟩ := domain_decode hΦ hQp hQ hF hu mark hr
  have hc' : C=p^a+r₀ := mark.injective (by
    change P.val (g Q u)^C=P.val (g Q u)^(p^a+r₀)
    rw [← hc,he,hU',g_frob (p := p),map_mul,map_pow,hr₀]
    exact (pow_add ..).symm)
  have hqa : Q≤p^a := hs ▸ Nat.pow_le_pow_right hp.out.pos (Nat.le_add_right s i)
  refine ⟨hN,hu,(depthTest_iff hQp (by omega) hF x u).mp hD,a,j,hqa,by omega,?_⟩
  have hden : g Q (x^p+u) ≠ 0 := fun hz => (pow_ne_zero _ hW₀) (by simpa [hz] using ht.symm)
  have hte := (eq_div_iff hden).mpr ht
  rw [hte,hW',← pow_mul,Nat.mul_comm (p^j)] at hpole
  exact hpole

theorem base_nonconstant (hΦ : IsPolePredicate p ℓ Φ) (hQp : IsPower p Q) (hQ : 25≤Q)
    {x u : RatFunc k} (hu : ¬IsConstant u) (hd : DepthGuard p ℓ Q Φ x u) :
    ¬IsConstant (x^p+u) := by
  obtain ⟨d,w,rfl,_,hs⟩ := separating_root (p := p) hu
  obtain ⟨v,rfl⟩ := depthGuard_implies_root hΦ hQp hQ hu (show HasRootAtDepth p (w^p^d) d from ⟨w,rfl⟩) hd
  have hb : ¬HasRootAtDepth p (v^p+w) 1 := by
    rintro ⟨z,hz⟩
    apply hs ⟨z-v,?_⟩
    simp only [pow_one] at hz ⊢
    rw [sub_pow_char,hz,add_sub_cancel_left]
  have hh : (v^(p^d))^p+w^(p^d)=(v^p+w)^(p^d) := by
    rw [add_pow_char_pow,← pow_mul,← pow_mul,Nat.mul_comm]
  intro hc
  have hdeg := (height_eq_zero_iff _).mpr (hh ▸ hc)
  rw [height_pow] at hdeg
  have hn := (Nat.mul_eq_zero.mp hdeg).resolve_left (pow_ne_zero _ hp.out.ne_zero)
  exact separating_nonconstant hb ((height_eq_zero_iff _).mp hn)

theorem heightTest_complete (hΦ : IsPolePredicate p ℓ Φ) (hQp : IsPower p Q) (hQ : 25≤Q)
    (hF : IsDirectedFrob p F) {x u : RatFunc k} {C : ℕ} (h : HeightBound p ℓ Q Φ C x u) :
    (heightTest p ℓ Q Φ F).Realize ![x,u,(g Q u)^C] := by
  obtain ⟨hu,hd,a,j,hQa,haC,hpole⟩ := h
  let U := u^(p^a)
  let W := (U-u)^(p^j)
  let r := (g Q u)^(C-p^a)
  let b := g Q (x^p+u)
  have hb : b ≠ 0 := g_ne_zero_of_nonconstant (base_nonconstant hΦ hQp hQ hu hd) (by omega)
  have hW : W≠0 := pow_ne_zero _ (g_ne_zero_of_nonconstant hu (show 1<p^a by omega))
  have hcycle : FrobOrbit p (u^Q) U := by
    obtain ⟨s,hs⟩ := hQp
    have hsa : s≤a := (pow_right_strictMono₀ hp.out.one_lt).le_iff_le.mp (hs ▸ hQa)
    refine ⟨a-s,?_⟩
    rw [← pow_mul,hs,← pow_add,Nat.add_sub_of_le hsa]
  apply (bound_iff ..).mpr
  refine ⟨U,W,r,W^ℓ/b,domain_canonical hΦ hQp (by omega) hF hu _,
    (depthTest_iff hQp (by omega) hF x u).mpr hd,(hF.nonconstant k _ _ _ hu).mpr hcycle,
    (hF.nonconstant k _ _ _ hu).mpr ⟨j,rfl⟩,hW,domain_canonical hΦ hQp (by omega) hF hu _,?_,
    div_mul_cancel₀ _ hb,?_⟩
  · simp only [U,r,g_frob (p := p),← pow_add,Nat.add_sub_of_le haC]
  · simpa only [W,U,b,← pow_mul,Nat.mul_comm (p^j),g] using hpole

theorem heightTest_constant (hΦ : IsPolePredicate p ℓ Φ) (hQp : IsPower p Q) (hQ : 25≤Q)
    (hF : IsDirectedFrob p F) {x u c : RatFunc k} (hu : IsConstant u)
    (h : (heightTest p ℓ Q Φ F).Realize ![x,u,c]) : IsConstant x := by
  obtain ⟨U,W,_,t,_,_,hU,hW,hW₀,_,_,ht,hpole⟩ := (bound_iff ..).mp h
  have huQ : IsConstant (u^Q) := by
    obtain ⟨a,rfl⟩ := hu
    exact ⟨a^Q,(map_pow ..).symm⟩
  have hCU := (hF.constant k _ _ _ hu hU).mp huQ
  have hCW := (hF.constant k _ _ _ hu hW).mp (constant_sub hCU hu)
  by_contra hx
  let B := x^p+u
  have hn : ¬IsConstant B := by
    intro hb
    have hc : IsConstant (x^p) := by simpa [B] using constant_sub hb hu
    have he := (height_eq_zero_iff _).mpr hc
    rw [height_pow] at he
    exact hx ((height_eq_zero_iff _).mp ((Nat.mul_eq_zero.mp he).resolve_left hp.out.ne_zero))
  obtain ⟨d,P,mark⟩ := exists_marked hn hQp (by omega)
  have hden : g Q B ≠ 0 := g_ne_zero_of_nonconstant hn (by omega)
  have he : t=W^ℓ/g Q B := (eq_div_iff hden).mpr ht
  have horder : P.PoleOfOrder t (p^d) := by
    refine ⟨pow_pos hp.out.pos _,?_⟩
    rw [he,map_div₀,map_pow,P.val_constant_unit hCW hW₀,one_pow,mark.value]
    rw [one_div,← WithZero.exp_neg,neg_neg]
  exact (hΦ.prime.coprime_iff_not_dvd.mp hΦ.coprime)
    (hΦ.prime.dvd_of_dvd_pow (hΦ.sound k t u hpole P (P.regular_constant hu) _ horder))

end
end Fpt.Arithmetic
