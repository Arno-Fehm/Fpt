import Fpt.Section01.Endomorphisms
import Fpt.Section01.Consequences

/-! Transfer from the polynomial ring to its fraction field in Pasten,
Proposition 4.14. A subset of the fraction field is represented over the
ring by pairs of numerator and denominator coordinates. Both polynomial
quantifier witnesses and the numerator/denominator pairs are relativized. -/
namespace Fpt.Fractions
open Polynomial Classical
noncomputable section
variable {k K A α β : Type} [Field k] [CommRing K] [CommRing A]

def restricted (φ : BinaryFormula) (ψ : EFormula α) (u : K) (z : α → K) : Prop :=
  ∃ w : Fin ψ.witnesses → K, (∀ j, φ.Holds (w j) u) ∧ ψ.matrix.Realize (Sum.elim z w)

theorem restricted_def (φ : BinaryFormula) (ψ : EFormula α) (t : β) (g : α → β) :
    ExDef (fun v : β → K => restricted φ ψ (v t) (v ∘ g)) := by
  let γ := β ⊕ Fin ψ.witnesses
  have hh (j : Fin ψ.witnesses) : ExDef (fun v : γ → K => φ.Holds (v (.inr j)) (v (.inl t))) := by
    have h : ExDef (fun v : Fin 2 → K => φ.Realize v) := ⟨φ,fun _ => Iff.rfl⟩
    apply (h.reindex ![Sum.inr j,Sum.inl t]).congr
    intro v
    have he : v ∘ ![Sum.inr j,Sum.inl t] = ![v (.inr j),v (.inl t)] := by funext i; fin_cases i <;> rfl
    exact iff_of_eq (congrArg φ.Realize he)
  let f : α ⊕ Fin ψ.witnesses → γ := Sum.map g id
  have hr := ((ExDef.allFinite _ hh).conj ((ExDef.qf (K := K) ψ.matrix).reindex f)).exFinite
  apply hr.congr
  intro v
  apply exists_congr
  intro w
  apply and_congr_right
  intro _
  have hv : Sum.elim v w ∘ f = Sum.elim (v ∘ g) w := by funext i; cases i <;> rfl
  rw [hv]

theorem restricted_image (φ : BinaryFormula) (ψ : EFormula α) (i : A →+* K)
    (hi : Function.Injective i) (u : K) (v : α → A)
    (hr : ∀ z, φ.Holds z u ↔ ∃ b, i b = z) :
    restricted φ ψ u (i ∘ v) ↔ ψ.Realize v := by
  constructor
  · rintro ⟨w,hw,hm⟩
    choose a ha using fun j => (hr _).mp (hw j)
    have h : i ∘ Sum.elim v a = Sum.elim (i ∘ v) w := by
      funext j
      cases j with
      | inl j => rfl
      | inr j => exact ha j
    exact ⟨a, (ψ.matrix.realize_congr i hi _).mp (by rwa [h])⟩
  · rintro ⟨w,hm⟩
    refine ⟨i ∘ w, fun j => (hr _).mpr ⟨w j,rfl⟩, ?_⟩
    have h : i ∘ Sum.elim v w = Sum.elim (i ∘ v) (i ∘ w) := by funext j; cases j <;> rfl
    rw [← h]
    exact (ψ.matrix.realize_congr i hi _).mpr hm

def polynomialParams (a : k) : Bool → Polynomial k
  | false => X
  | true => C a

/-- The total quotient map on pairs; on pairs whose denominator is zero
the denominator is replaced by one, as in the standard enumeration. -/

def tuple {n} (v : Fin (n+n) → Polynomial k) (j : Fin n) : RatFunc k :=
  algebraMap (Polynomial k) (RatFunc k) (v (j.castAdd n)) /
    (if v (Fin.natAdd n j) = 0 then (1 : RatFunc k) else algebraMap (Polynomial k) (RatFunc k) (v (Fin.natAdd n j)))

private abbrev Context (n : ℕ) := (Fin n ⊕ Bool) ⊕ Fin (n+n)
private def names {n} : Fin (n+n) ⊕ Bool → Context n
  | .inl j => .inr j
  | .inr b => .inl (.inr b)

theorem transfer {p n : ℕ} [Finite k] [CharP k p] {φ : BinaryFormula} (hmain : DefinesPolyRing p φ)
    (a : k) (s : (Fin n → RatFunc k) → Prop)
    (h : NamedDef (polynomialParams a) (fun v : Fin (n+n) → Polynomial k => s (tuple v))) :
    NamedDef (ParameterElimination.params a) s := by
  classical
  obtain ⟨ψ,hψ⟩ := h
  let i := algebraMap (Polynomial k) (RatFunc k)
  have hi : Function.Injective i := RatFunc.algebraMap_injective k
  have hφ (z) : φ.Holds z (RatFunc.X : RatFunc k) ↔ ∃ b, i b = z := by
    rw [hmain k]
    exact exists_congr (fun b => by rw [RatFunc.aeval_X_left_eq_algebraMap])
  let t : Context n := .inl (.inr false)
  let geom (v : Context n → RatFunc k) :=
    (∀ j : Fin (n+n), φ.Holds (v (.inr j)) (v t)) ∧
    (∀ j : Fin n, v (.inr (j.natAdd n)) ≠ 0 ∧
      v (.inl (.inl j)) * v (.inr (j.natAdd n)) = v (.inr (j.castAdd n))) ∧
    restricted φ ψ (v t) (v ∘ names)
  have hg : ExDef geom := by
    have hbase : ExDef (fun v : Fin 2 → RatFunc k => φ.Realize v) := ⟨φ,fun _ => Iff.rfl⟩
    have hring (j : Fin (n+n)) : ExDef (fun v : Context n → RatFunc k => φ.Holds (v (.inr j)) (v t)) := by
      apply (hbase.reindex ![(Sum.inr j : Context n),t]).congr
      intro v
      have he : v ∘ ![(Sum.inr j : Context n),t] = ![v (.inr j), v t] := by funext i; fin_cases i <;> rfl
      exact iff_of_eq (congrArg φ.Realize he)
    have hpair (j : Fin n) : ExDef (fun v : Context n → RatFunc k =>
        v (.inr (j.natAdd n)) ≠ 0 ∧ v (.inl (.inl j)) * v (.inr (j.natAdd n)) = v (.inr (j.castAdd n))) := by
      let d : Term (Context n) := MvPolynomial.X (.inr (j.natAdd n))
      let b : Term (Context n) := MvPolynomial.X (.inr (j.castAdd n))
      let x : Term (Context n) := MvPolynomial.X (.inl (.inl j))
      exact ((ExDef.unequal d 0).conj (ExDef.equal (x*d) b)).congr (fun _ => by simp [d,b,x])
    exact (ExDef.allFinite _ hring).conj ((ExDef.allFinite _ hpair).conj (restricted_def φ ψ t names))
  obtain ⟨χ,hχ⟩ := hg.exFinite
  refine ⟨χ, fun x => (hχ _).trans ?_⟩
  let η := Sum.elim x (ParameterElimination.params a)
  have hv (v : Fin (n+n) → Polynomial k) :
      Sum.elim η (i ∘ v) ∘ names = i ∘ Sum.elim v (polynomialParams a) := by
    funext j
    rcases j with j|b
    · rfl
    · cases b <;> simp [η,i,names,polynomialParams,ParameterElimination.params,Function.comp_def]
  constructor
  · rintro ⟨w,hw,hfrac,hmat⟩
    choose v hv' using fun j => (hφ _).mp (hw j)
    have he : i ∘ v = w := funext hv'
    have hh : restricted φ ψ RatFunc.X (i ∘ Sum.elim v (polynomialParams a)) := by
      rw [← hv,he]
      exact hmat
    have hs := (hψ v).mp ((restricted_image φ ψ i hi _ _ hφ).mp hh)
    have heq : tuple v = x := by
      funext j
      obtain ⟨hn,hd⟩ := hfrac j
      have hd' : x j * i (v (j.natAdd n)) = i (v (j.castAdd n)) := by simpa only [hv',Sum.elim_inl,Sum.elim_inr] using hd
      have hne : i (v (j.natAdd n)) ≠ 0 := by simpa only [hv'] using hn
      have hnn : v (j.natAdd n) ≠ 0 := fun h => hne (by rw [h, map_zero])
      simpa only [tuple,ite_eq_right hnn] using (div_eq_iff hne).mpr hd'.symm
    exact heq ▸ (show s (tuple v) from hs)
  · intro hx
    let v : Fin (n+n) → Polynomial k := Fin.addCases (fun j => (x j).num) (fun j => (x j).denom)
    have vn (j : Fin n) : v (j.castAdd n) = (x j).num := Fin.addCases_left _
    have vd (j : Fin n) : v (Fin.natAdd n j) = (x j).denom := Fin.addCases_right _
    have he : tuple v = x := by
      funext j
      simp only [tuple,vn,vd, RatFunc.denom_ne_zero, ite_false, RatFunc.num_div_denom]
    refine ⟨i ∘ v, fun j => (hφ _).mpr ⟨_,rfl⟩, ?_, ?_⟩
    · intro j
      have hn := RatFunc.algebraMap_ne_zero (RatFunc.denom_ne_zero (x j))
      have hm := (div_eq_iff hn).mp (RatFunc.num_div_denom (x j))
      change i (v (Fin.natAdd n j)) ≠ 0 ∧ x j * i (v (Fin.natAdd n j)) = i (v (j.castAdd n))
      simpa only [vd,vn,i] using And.intro hn hm.symm
    · change restricted φ ψ RatFunc.X (Sum.elim η (i ∘ v) ∘ names)
      rw [hv]
      apply (restricted_image φ ψ i hi _ _ hφ).mpr
      exact (hψ _).mpr (show s (tuple v) by rw [he]; exact hx)

end
end Fpt.Fractions
