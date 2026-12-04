import Fpt.Section01.Definability
import Fpt.Section01.Notation
import Fpt.References.DDF
import Mathlib.Algebra.Polynomial.Eval.Degree

/-! Parameter elimination in Corollary 1.3(b). Instead of naming the
minimal polynomial of a primitive element we quantify a copy of the entire
finite constant field. Its addition and multiplication tables are finite
conjunctions of equations over the prime ring. -/
noncomputable section
namespace Fpt
open Polynomial
open scoped IntermediateField

def EndInvariant {K α : Type} [Field K] (s : (α → K) → Prop) : Prop :=
  ∀ (σ : K →+* K) v, s v → s (σ ∘ v)

def NamedDef {K I α : Type} [CommRing K] (params : I → K) (s : (α → K) → Prop) : Prop :=
  ∃ φ : EFormula (α ⊕ I), ∀ v, φ.Realize (Sum.elim v params) ↔ s v

def RingTable {k K : Type} [Field k] [Field K] (c : k → K) : Prop :=
  c 0 = 0 ∧ c 1 = 1 ∧ (∀ a b, c (a+b) = c a + c b) ∧ (∀ a b, c (a*b) = c a * c b)

namespace RingTable
variable {k K α : Type} [Field k] [Field K]

def toRingHom {c : k → K} (h : RingTable c) : k →+* K where
  toFun := c
  map_zero' := h.1
  map_one' := h.2.1
  map_add' := h.2.2.1
  map_mul' := h.2.2.2

theorem of_ringHom (c : k →+* K) : RingTable c :=
  ⟨c.map_zero, c.map_one, c.map_add, c.map_mul⟩

open MvPolynomial in
theorem exDef [Finite k] (j : k → α) : ExDef (fun v : α → K => RingTable (v ∘ j)) := by
  have hz : ExDef (fun v : α → K => v (j 0) = 0) :=
    (ExDef.equal (X (j 0)) 0).congr (fun _ => by simp)
  have ho : ExDef (fun v : α → K => v (j 1) = 1) :=
    (ExDef.equal (X (j 1)) 1).congr (fun _ => by simp)
  have hAdd : ExDef (fun v : α → K => ∀ a b, v (j (a+b)) = v (j a) + v (j b)) := by
    refine ExDef.allFinite _ fun a => ExDef.allFinite _ fun b => ?_
    exact (ExDef.equal (X (j (a+b))) (X (j a) + X (j b))).congr (fun _ => by simp)
  have hMul : ExDef (fun v : α → K => ∀ a b, v (j (a*b)) = v (j a) * v (j b)) := by
    refine ExDef.allFinite _ fun a => ExDef.allFinite _ fun b => ?_
    exact (ExDef.equal (X (j (a*b))) (X (j a) * X (j b))).congr (fun _ => by simp)
  exact hz.conj (ho.conj (hAdd.conj hMul))

end RingTable

namespace ParameterElimination
variable {k : Type} [Field k]

/-- Any copy of the finite field in its rational function field is obtained
by changing the identification of the constants by an automorphism. -/
theorem constant_automorphism [Fintype k] (c : k →+* RatFunc k) :
    ∃ e : k ≃+* k, ∀ a, RatFunc.C (e a) = c a := by
  classical
  have h (a : k) : ∃ b : k, c a = RatFunc.C b :=
    (DDF.pow_card_eq_iff_constant _).mp (by rw [← map_pow, FiniteField.pow_card])
  choose f hf using h
  let g : k →+* k := {
    toFun := f
    map_zero' := RatFunc.C_injective (by rw [← hf, map_zero, map_zero])
    map_one' := RatFunc.C_injective (by rw [← hf, map_one, map_one])
    map_add' := fun a b => RatFunc.C_injective (by rw [map_add, ← hf, ← hf, ← hf, map_add])
    map_mul' := fun a b => RatFunc.C_injective (by rw [map_mul, ← hf, ← hf, ← hf, map_mul]) }
  exact ⟨RingEquiv.ofBijective g ⟨g.injective, Finite.surjective_of_injective g.injective⟩,
    fun a => (hf a).symm⟩

def coeffEquiv (e : k ≃+* k) : RatFunc k ≃+* RatFunc k :=
  IsFractionRing.ringEquivOfRingEquiv (Polynomial.mapEquiv e)

@[simp] theorem coeffEquiv_C (e : k ≃+* k) (a : k) :
    coeffEquiv e (RatFunc.C a) = RatFunc.C (e a) := by
  change coeffEquiv e (algebraMap (Polynomial k) (RatFunc k) (.C a)) = _
  rw [coeffEquiv, IsFractionRing.ringEquivOfRingEquiv_algebraMap]
  change algebraMap (Polynomial k) _ ((C a).map e) = _
  simp

@[simp] theorem coeffEquiv_X (e : k ≃+* k) :
    coeffEquiv e RatFunc.X = RatFunc.X := by
  rw [← RatFunc.algebraMap_X, coeffEquiv, IsFractionRing.ringEquivOfRingEquiv_algebraMap]
  change algebraMap (Polynomial k) _ (X.map e.toRingHom) = _
  simp

theorem exists_endomorphism [Fintype k] (c : k →+* RatFunc k) (u : RatFunc k)
    (hu : u ^ Fintype.card k ≠ u) :
    ∃ σ : RatFunc k →+* RatFunc k, σ RatFunc.X = u ∧
      (∀ a, σ (RatFunc.C a) = c a) ∧
      ∀ y ∈ IntermediateField.adjoin k {u}, ∃ z, σ z = y := by
  obtain ⟨e,he⟩ := constant_automorphism c
  have ht := RatFunc.transcendental_of_ne_C u (mt (DDF.pow_card_eq_iff_constant u).mpr hu)
  let s := RatFunc.algEquivOfTranscendental u ht
  let j := (IntermediateField.adjoin k {u}).val.toRingHom
  let σ := j.comp (s.toRingHom.comp (coeffEquiv e).toRingHom)
  refine ⟨σ, ?_, ?_, ?_⟩
  · change ((s (coeffEquiv e RatFunc.X) : IntermediateField.adjoin k {u}) : RatFunc k) = u
    rw [coeffEquiv_X]
    exact RatFunc.algEquivOfTranscendental_X u ht
  · intro a
    change ((s (coeffEquiv e (RatFunc.C a)) : IntermediateField.adjoin k {u}) : RatFunc k) = c a
    rw [coeffEquiv_C]
    change ((s (algebraMap k (RatFunc k) (e a)) : IntermediateField.adjoin k {u}) : RatFunc k) = c a
    rw [s.commutes]
    exact he a
  · intro y hy
    exact ⟨(coeffEquiv e).symm (s.symm ⟨y,hy⟩), by simp [σ,j]⟩

/-- Syntactic locations of the original input, the candidate image of every
constant, the image of the generator, and the matrix witnesses. -/
private abbrev Context (α k : Type) (r : ℕ) := α ⊕ ((k ⊕ Unit) ⊕ Fin r)
private def uVar {α k r} : Context α k r := .inr (.inl (.inr ()))
private def cVar {α k r} (a : k) : Context α k r := .inr (.inl (.inl a))
private def wVar {α k r} (j : Fin r) : Context α k r := .inr (.inr j)

private def forgetNames {α k r} (a : k) : (α ⊕ Bool) ⊕ Fin r → Context α k r
  | .inl (.inl i) => .inl i
  | .inl (.inr false) => uVar
  | .inl (.inr true) => cVar a
  | .inr j => wVar j

def params (α : k) : Bool → RatFunc k
  | false => RatFunc.X
  | true => RatFunc.C α

/-- The converse of preservation under endomorphisms for sets already defined
with the generator and a finite-field parameter. Both input coordinates and
quantifier witnesses are restricted to the image subfield. -/
theorem remove_parameters {α : Type} [Finite α] [Fintype k] {s : (α → RatFunc k) → Prop}
    {a : k} (hn : NamedDef (params a) s)
    (hs : EndInvariant s)
    (hsub : ExDef (fun v : Fin 2 → RatFunc k => v 0 ∈ IntermediateField.adjoin k {v 1})) :
    ExDef s := by
  classical
  obtain ⟨φ,hφ⟩ := hn
  let V := Context α k φ.witnesses
  let test (v : V → RatFunc k) := v uVar ^ Fintype.card k ≠ v uVar ∧
    RingTable (v ∘ cVar) ∧
    (∀ i : α, v (.inl i) ∈ IntermediateField.adjoin k {v uVar}) ∧
    (∀ j : Fin φ.witnesses, v (wVar j) ∈ IntermediateField.adjoin k {v uVar}) ∧
    φ.matrix.Realize (v ∘ forgetNames a)
  have htest : ExDef test := by
    have hU : ExDef (fun v : V → RatFunc k => v uVar ^ Fintype.card k ≠ v uVar) :=
      (ExDef.unequal (MvPolynomial.X uVar ^ Fintype.card k) (MvPolynomial.X uVar)).congr
        (fun _ => by simp)
    have hRange (i : V) : ExDef (fun v : V → RatFunc k => v i ∈ IntermediateField.adjoin k {v uVar}) :=
      (hsub.reindex ![i,uVar]).congr (fun _ => by rfl)
    exact hU.conj ((RingTable.exDef cVar).conj
      ((ExDef.allFinite _ (fun i : α => hRange (.inl i))).conj
      ((ExDef.allFinite _ (fun j : Fin φ.witnesses => hRange (wVar j))).conj
        ((ExDef.qf φ.matrix).reindex (forgetNames a)))))
  refine htest.exFinite.congr ?_
  intro x
  constructor
  · rintro ⟨v, hu, hc, hx, hw, hm⟩
    let val : V → RatFunc k := Sum.elim x v
    let c : k →+* RatFunc k := hc.toRingHom
    obtain ⟨σ,hU,hC,hR⟩ := exists_endomorphism c (val uVar) hu
    choose x' hx' using fun i => hR (x i) (hx i)
    choose w' hw' using fun j => hR (val (wVar j)) (hw j)
    have equiv : val ∘ forgetNames a = σ ∘ Sum.elim (Sum.elim x' (params a)) w' := by
      funext i
      rcases i with ((i|b)|j)
      · exact (hx' i).symm
      · cases b
        · exact hU.symm
        · exact (hC a).symm
      · exact (hw' j).symm
    have hmat : φ.matrix.Realize (val ∘ forgetNames a) := hm
    rw [equiv] at hmat
    have pr := (φ.matrix.realize_congr σ σ.injective _).mp hmat
    have hss := hs σ x' ((hφ _).mp ⟨w', pr⟩)
    exact (show σ ∘ x' = x from funext hx') ▸ hss
  · intro hx
    obtain ⟨w,hw⟩ := (hφ x).mpr hx
    let v : (k ⊕ Unit) ⊕ Fin φ.witnesses → RatFunc k :=
      Sum.elim (Sum.elim RatFunc.C fun _ => RatFunc.X) w
    refine ⟨v, ?_, RingTable.of_ringHom RatFunc.C, ?_, ?_, ?_⟩
    · intro he
      have hcon := (DDF.pow_card_eq_iff_constant (RatFunc.X : RatFunc k)).mp he
      obtain ⟨b,hb⟩ := hcon
      have h := congrArg RatFunc.num hb
      exact Polynomial.X_ne_C b (by simpa using h)
    · intro i
      change x i ∈ IntermediateField.adjoin k {(RatFunc.X : RatFunc k)}
      rw [RatFunc.adjoin_X]
      trivial
    · intro j
      change w j ∈ IntermediateField.adjoin k {(RatFunc.X : RatFunc k)}
      rw [RatFunc.adjoin_X]
      trivial
    · convert hw using 2
      funext i
      rcases i with ((i|b)|j)
      · rfl
      · cases b <;> rfl
      · rfl

end ParameterElimination
end Fpt
