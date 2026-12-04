import Fpt.Section01.Computability
import Fpt.References.DDFRank
import Fpt.References.PastenUniversal

/-! Corollary 1.4. One fixed universal formula works for every arity, since
tuple pairing is a ring term with the parameter t, and term substitution adds
no existential quantifiers. -/

namespace Fpt
open MvPolynomial
noncomputable section

/-- All field elements are available as parameters. Each particular formula
only uses finitely many of them. -/
def RankAtMost {K : Type} [CommRing K] {n : ℕ} (N : ℕ) (s : (Fin n → K) → Prop) : Prop :=
  ∃ χ : EFormula (Fin n ⊕ K), χ.witnesses ≤ N ∧
    ∀ x, χ.Realize (Sum.elim x id) ↔ s x

private def programTag {k : Type} [Field k] (m : ℕ) : RationalCodes.Code k :=
  ([(m,1)],[(0,1)])

private theorem programTag_prim {k : Type} [Field k] [Primcodable k] :
    Primrec (programTag (k := k)) :=
  (Primrec.list_cons.comp (Primrec.id.pair (Primrec.const 1)) (Primrec.const [])).pair (Primrec.const _)

private theorem programTag_val {k : Type} [Field k] (m : ℕ) :
    RationalCodes.val (programTag (k := k) m) = RatFunc.X ^ m := by
  simp [programTag,RationalCodes.val,RationalCodes.safe,← Polynomial.C_mul_X_pow_eq_monomial]

private theorem programTag_injective {k : Type} [Field k] :
    Function.Injective (RationalCodes.val ∘ programTag (k := k)) := by
  intro a b h
  simp only [Function.comp_apply,programTag_val] at h
  have he := congrArg RatFunc.intDegree h
  simpa [DDFRank.intDegree_pow,RatFunc.intDegree_X] using he

private theorem pack_image {k : Type} [Field k] (p n : ℕ)
    {s : (Fin n → RatFunc k) → Prop} (h : NamedDef (id : RatFunc k → RatFunc k) s) :
    NamedDef (id : RatFunc k → RatFunc k)
      (fun y : Fin 1 → RatFunc k => ∃ x, s x ∧ DDFRank.pack p RatFunc.X x = y 0) := by
  obtain ⟨φ,hφ⟩ := h
  let V := (Fin 1 ⊕ RatFunc k) ⊕ Fin n
  let g : Fin n ⊕ RatFunc k → V := Sum.elim Sum.inr (fun a => .inl (.inr a))
  let t : Term V := X (.inl (.inr RatFunc.X))
  let z (j : Fin n) : Term V := X (.inr j)
  let eqn : EFormula V := EFormula.atom (DDFRank.pack p t z) (X (.inl (.inl 0)))
  let ψ := ((φ.call (X ∘ g)).conj eqn).quantify
  refine ⟨ψ, ?_⟩
  intro y
  simp only [ψ,EFormula.realize_quantify]
  apply exists_congr
  intro x
  have henv : (fun j => eval₂Hom (Int.castRingHom (RatFunc k)) (Sum.elim (Sum.elim y id) x) ((X ∘ g) j)) =
      Sum.elim x id := by funext j; cases j <;> simp [g]
  simp only [EFormula.realize_conj,EFormula.realize_call,henv,hφ,eqn,EFormula.realize_atom,
    DDFRank.eval_pack,t,z,eval₂Hom_X',Sum.elim_inl,Sum.elim_inr,id_eq]

/-- Finite existential rank, from the uniform polynomial definition and the
finite-field DPRM theorem. The numerical bound depends on k and not on n. -/
theorem finite_existential_rank {p : ℕ} [Fact p.Prime] {φ : BinaryFormula} (hmain : DefinesPolyRing p φ)
    (hd : Demeyer.PolynomialDPRM p) (k : Type) [Field k] [Fintype k] [CharP k p]
    [Algebra (ZMod p) k] [Primcodable k] (a : k)
    (ha : IntermediateField.adjoin (ZMod p) ({a} : Set k) = ⊤) :
    ∃ N : ℕ, ∀ n : ℕ, ∀ s : (Fin n → RatFunc k) → Prop,
      NamedDef (id : RatFunc k → RatFunc k) s → RankAtMost N s := by
  let P := RationalCodes.presentation (k := k)
  let U := Pasten.universal P programTag
  obtain ⟨χ,hχ⟩ := (dprm_with_names hmain hd a ha U).mpr (Pasten.universal_ce P _ programTag_prim)
  refine ⟨χ.witnesses, ?_⟩
  intro n s hs
  let Y (y : Fin 1 → RatFunc k) := ∃ x, s x ∧ DDFRank.pack p RatFunc.X x = y 0
  obtain ⟨ψ,hψ⟩ := pack_image p n hs
  have hce : P.CE Y := (P.realize_ce id ψ).of_eq (fun _ => hψ _)
  obtain ⟨c,hc⟩ := Pasten.universal_section P programTag programTag_injective Y hce
  let V := Fin n ⊕ RatFunc k
  let t : Term V := X (.inr RatFunc.X)
  let z (j : Fin n) : Term V := X (.inl j)
  let g : Fin 2 ⊕ Bool → Term V := Sum.elim ![DDFRank.pack p t z, X (.inr c)]
    (fun b => X (.inr (ParameterElimination.params a b)))
  refine ⟨χ.call g,le_rfl, ?_⟩
  intro x
  have henv : (fun j => eval₂Hom (Int.castRingHom (RatFunc k)) (Sum.elim x id) (g j)) =
      Sum.elim ![DDFRank.pack p RatFunc.X x,c] (ParameterElimination.params a) := by
    funext j
    rcases j with j|b
    · fin_cases j
      · change (eval₂Hom _ _ (DDFRank.pack p t z)) = DDFRank.pack p RatFunc.X x
        simp only [DDFRank.eval_pack,t,z,eval₂Hom_X',Sum.elim_inl,Sum.elim_inr,id_eq]
      · change (eval₂Hom _ _ (X (Sum.inr c))) = c
        simp
    · simp [g]
  rw [EFormula.realize_call,henv,hχ]
  change Pasten.universal P programTag ![DDFRank.pack p RatFunc.X x,c] ↔ s x
  rw [hc]
  change (∃ w, s w ∧ DDFRank.pack p RatFunc.X w = DDFRank.pack p RatFunc.X x) ↔ s x
  constructor
  · rintro ⟨w,hw,he⟩
    exact DDFRank.pack_injective p n he ▸ hw
  · exact fun h => ⟨x,h,rfl⟩

end
end Fpt
