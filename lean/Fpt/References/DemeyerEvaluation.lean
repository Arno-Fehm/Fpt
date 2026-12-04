import Fpt.References.DemeyerPacking
import Fpt.Section02.EncodingEvaluation

/-! The polynomial-ring evaluation graph with the indeterminate named.
Splitting the powers into their residue classes modulo λ gives the value at
T from the packed values at T^λ. -/
namespace Fpt.DemeyerNative
open Polynomial
noncomputable section
variable {p : ℕ} [hp : Fact p.Prime]

private def Parts (p D : ℕ) (a : Fin (D+1) → ℕ) :=
  Encoding.decode p (a 0) =
    ∑ j : Fin D, X^(j:ℕ)*(Encoding.decode p (a j.succ)).comp (X^D)

private theorem parts_re (D : ℕ) : REPred (Parts p D) := by
  let : Primcodable (ZMod p) := Primcodable.ofEquiv _ (Fintype.equivFin (ZMod p))
  let A := Fin (D+1) → ℕ
  have poly (i : Fin (D+1)) : Encoding.Represented (fun a : A => Encoding.decode p (a i)) :=
    ⟨fun a => Encoding.sparse p (a i),Encoding.sparse_prim.comp (Primrec.fin_app.comp Primrec.id (Primrec.const i)),
      fun _ => Encoding.sparse_val _⟩
  exact ((poly 0).equal (Encoding.Represented.sum (fun j : Fin D =>
    (Encoding.Represented.const (X^(j:ℕ))).mul
      ((poly j.succ).comp (Encoding.Represented.const (X^D)))))).computablePred.to_re

private theorem mapped_parts {k : Type} [Field k] [CharP k p] {D : ℕ}
    (f : Polynomial (ZMod p)) (a : Fin D → Polynomial (ZMod p))
    (h : f=∑ j : Fin D, X^(j:ℕ)*(a j).comp (X^D)) :
    f.map (ZMod.castHom (dvd_refl p) k) = ∑ j : Fin D, X^(j:ℕ)*
      ((a j).map (ZMod.castHom (dvd_refl p) k)).comp (X^D) := by
  simpa [Polynomial.map_comp] using congrArg (Polynomial.mapRingHom (ZMod.castHom (dvd_refl p) k)) h

private theorem decompose_at_degree {k : Type} [Field k] {D : ℕ} (h : Polynomial k)
    (hm : h.Monic) (hd : h.natDegree = D) (hD : 0<D) (f : Polynomial k) :
    ∃ a : Fin D → Polynomial k, f=∑ j : Fin D, X^(j:ℕ)*(a j).comp h := by
  subst D
  exact Encoding.exists_decomposition h hm hD f

/-- Evaluation of every prime-field polynomial, uniformly in the finite
extension of the constants. The first argument is its canonical numerical
code, the second is the polynomial under test and the third names T. -/
theorem prime_evaluation_of_interfaces (hnum : Numerical p) {U B : EFormula (Fin 3)}
    (hU : PowersOfOneAdd p U) (hB : DegreeBounds p B) :
    ∃ E : EFormula (Fin 3), ∀ (k : Type) [Field k] [Finite k] [CharP k p]
      (f : Polynomial (ZMod p)) (x : Polynomial k), E.Realize ![X^(Encoding.code f),x,X] ↔
        x = f.map (ZMod.castHom (dvd_refl p) k) := by
  let D := Pasten.lambda p
  obtain ⟨P,hP⟩ := packed_evaluation_of_interfaces hnum hU hB
  obtain ⟨H,hH⟩ := hnum (Parts p D) (parts_re D)
  refine ⟨Encoding.evalFormula D H P,?_⟩
  intro k _ _ _ f x
  let i := ZMod.castHom (dvd_refl p) k
  rw [Encoding.evalFormula_iff]
  constructor
  · rintro ⟨cs,xs,hr,hx,hxs⟩
    obtain ⟨v,hv,hrel⟩ := (hH k _).mp hr
    have hv₀ : (X : Polynomial k)^(Encoding.code f)=X^(v 0) := hv 0
    have he : Encoding.code f = v 0 := by simpa using congrArg Polynomial.natDegree hv₀
    have hh : f=∑ j : Fin D, X^(j:ℕ)*(Encoding.decode p (v j.succ)).comp (X^D) := by
      change Encoding.decode p (v 0)=_ at hrel
      rwa [← he,Encoding.decode_code] at hrel
    have hout (j : Fin D) : xs j = ((Encoding.decode p (v j.succ)).map i).comp (X^D) := by
      have hcs : cs j=X^(v j.succ) := hv j.succ
      exact (hP k _ _).mp (hcs ▸ hxs j)
    rw [hx,mapped_parts f _ hh]
    exact Finset.sum_congr rfl fun j _ => congrArg (fun w => X^(j:ℕ)*w) (hout j)
  · intro he
    have hD : 0<D := pow_pos (Pasten.rho_prime p).pos _
    obtain ⟨a,ha⟩ := decompose_at_degree ((X : Polynomial (ZMod p))^D)
      (monic_X_pow D) (natDegree_X_pow D) hD f
    let v : Fin (D+1) → ℕ := Fin.cons (Encoding.code f) (fun j => Encoding.code (a j))
    have hr : Parts p D v := by simpa only [Parts,v,Fin.cons_zero,Fin.cons_succ,Encoding.decode_code] using ha
    let cs (j : Fin D) := (X : Polynomial k)^(Encoding.code (a j))
    let ys (j : Fin D) := ((a j).map i).comp (X^D)
    refine ⟨cs,ys,?_,he.trans (mapped_parts f a ha),?_⟩
    · apply (hH k _).mpr
      refine ⟨v,?_,hr⟩
      intro j
      refine Fin.cases rfl (fun i => ?_) j
      rfl
    · intro j
      apply (hP k (Encoding.code (a j)) _).mpr
      simp [ys,D,i]

end
end Fpt.DemeyerNative
