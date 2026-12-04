import Fpt.Section02.CoefficientExpansion
import Fpt.Section02.ComputableCodes
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.RingTheory.PowerBasis

/-! Computable numerical codes for tuples of κ-polynomials. A polynomial
is represented by its prime-field coordinate polynomials in the power basis
of the named generator of κ. -/

namespace Fpt.PowerBasisCodes
noncomputable section
open Polynomial
open scoped BigOperators
variable {p n d : ℕ} [hp : Fact p.Prime] {k : Type} [Field k] [Algebra (ZMod p) k]

def index (i : Fin n) (j : Fin d) : Fin (n*d) := finProdFinEquiv (i,j)

def assemble (a : k) (c : Fin d → ℕ) : Polynomial k :=
  ∑ j : Fin d, C (a^(j:ℕ)) * (Encoding.decode p (c j)).map (algebraMap (ZMod p) k)

def tuple (a : k) (c : Fin (n*d) → ℕ) (i : Fin n) : Polynomial k :=
  assemble (p := p) a (fun j => c (index i j))

theorem assemble_onto (B : PowerBasis (ZMod p) k) :
    Function.Surjective (assemble (p := p) (d := B.dim) B.gen) := by
  intro f
  obtain ⟨b,h⟩ := expandPolynomial B.basis f
  exact ⟨fun j => Encoding.code (b j),by simpa only [assemble,Encoding.decode_code,←B.basis_eq_pow] using h.symm⟩

theorem tuple_onto (B : PowerBasis (ZMod p) k) :
    Function.Surjective (tuple (p := p) (d := B.dim) (n := n) B.gen) := by
  intro z
  choose c hc using fun j => assemble_onto B (z j)
  let v (j : Fin (n*B.dim)) := c (finProdFinEquiv.symm j).1 (finProdFinEquiv.symm j).2
  refine ⟨v, funext fun j => ?_⟩
  have h (i : Fin B.dim) : v (index j i) = c j i := by
    change c (finProdFinEquiv.symm (finProdFinEquiv (j,i))).1 (finProdFinEquiv.symm (finProdFinEquiv (j,i))).2 = _
    rw [Equiv.symm_apply_apply]
  simpa only [tuple,h] using hc j

private def mapCoeffs (l : PolynomialCodes.Code (ZMod p)) : PolynomialCodes.Code k :=
  l.map (fun m => (m.1,algebraMap (ZMod p) k m.2))

private theorem val_map (l : PolynomialCodes.Code (ZMod p)) : PolynomialCodes.val (mapCoeffs l) =
    (PolynomialCodes.val l).map (algebraMap (ZMod p) k) := by
  induction l with
  | nil => simp [mapCoeffs]
  | cons m l ih =>
    change monomial m.1 (algebraMap (ZMod p) k m.2) + PolynomialCodes.val (mapCoeffs l) = _
    simp [ih,Polynomial.map_add]

private def assembleCode (a : k) (c : Fin (n*d) → ℕ) (i : Fin n) : PolynomialCodes.Code k :=
  (List.ofFn (fun j : Fin d => PolynomialCodes.mul [(0,a^(j:ℕ))]
    (mapCoeffs (Encoding.sparse p (c (index i j)))))).flatten

private theorem val_flat (l : List (PolynomialCodes.Code k)) :
    PolynomialCodes.val l.flatten = (l.map PolynomialCodes.val).sum := by
  induction l with
  | nil => simp
  | cons a l ih => simp [ih]

private theorem assembleCode_val (a : k) (c : Fin (n*d) → ℕ) (i : Fin n) :
    PolynomialCodes.val (assembleCode (p := p) a c i) = tuple (p := p) a c i := by
  simp [assembleCode,val_flat,List.map_ofFn,List.sum_ofFn,Function.comp_def,val_map,Encoding.sparse_val,tuple,assemble]

section Computability
variable [Finite k] [Primcodable k] [Primcodable (ZMod p)]

omit [Finite k] in
private theorem mapCoeffs_prim : Primrec (mapCoeffs (p := p) (k := k)) :=
  Primrec.list_map Primrec.id ((Primrec.fst.comp Primrec.snd).pair
    ((Primrec.dom_finite (algebraMap (ZMod p) k)).comp (Primrec.snd.comp Primrec.snd)))

private theorem assembleCode_prim (a : k) (i : Fin n) :
    Primrec (fun c : Fin (n*d) → ℕ => assembleCode (p := p) a c i) := by
  let h (c : Fin (n*d) → ℕ) (j : Fin d) := PolynomialCodes.mul [(0,a^(j:ℕ))]
    (mapCoeffs (Encoding.sparse p (c (index i j))))
  have hh (j : Fin d) : Primrec (fun c => h c j) :=
    PolynomialCodes.mul_prim.comp (Primrec.const _) (mapCoeffs_prim.comp
      (Encoding.sparse_prim.comp (Primrec.fin_app.comp Primrec.id (Primrec.const _))))
  have ht : Primrec (fun c => h c) := Primrec.fin_curry.mpr (Primrec.fin_curry₁.mpr hh).swap
  apply Primrec.list_flatten.comp
  simpa only [List.Vector.toList_ofFn] using (Primrec.vector_toList.comp (Primrec.vector_ofFn'.comp ht))

theorem tuple_ce (a : k) (s : (Fin n → Polynomial k) → Prop) (hs : PolynomialCodes.presentation.CE s) :
    REPred (fun v : Fin (n*d) → ℕ => s (tuple (p := p) a v)) := by
  have hc : Primrec (fun v : Fin (n*d) → ℕ => assembleCode (p := p) a v) :=
    Primrec.fin_curry.mpr (Primrec.fin_curry₁.mpr (assembleCode_prim a)).swap
  have h : REPred (fun v : Fin (n*d) → ℕ => s (PolynomialCodes.val ∘ assembleCode (p := p) a v)) :=
    Partrec.comp (show REPred _ from hs) hc.to_comp
  exact h.of_eq (fun x => by simp [Function.comp_def,assembleCode_val])

end Computability
end
end Fpt.PowerBasisCodes
