import Mathlib.RingTheory.Nullstellensatz
import Mathlib.RingTheory.Ideal.KrullsHeightTheorem

/-! A coordinate count for polynomial maps whose origin fiber is isolated. -/

namespace Fpt.MilneConstant

open MvPolynomial

private theorem nat_le_height_origin {k : Type*} [Field k] (r : ℕ) :
    (r : ℕ∞) ≤ (RingHom.ker (aeval (R := k) (0 : Fin r → k)).toRingHom).height := by
  classical
  let R := MvPolynomial (Fin r) k
  let φ (j : Fin (r + 1)) : R →ₐ[k] R :=
    aeval (fun i : Fin r => if i.val < j.val then 0 else X i)
  have hφ (j : Fin (r + 1)) (i : Fin r) :
      φ j (X i) = if i.val < j.val then 0 else X i :=
    MvPolynomial.aeval_X _ _
  let p (j : Fin (r + 1)) : PrimeSpectrum R :=
    ⟨RingHom.ker (φ j).toRingHom, RingHom.ker_isPrime (φ j).toRingHom⟩
  have hp : StrictMono p := by
    intro a b hab
    have hc : (φ b).comp (φ a) = φ b := by
      apply MvPolynomial.algHom_ext
      intro i
      change φ b (φ a (X i)) = φ b (X i)
      by_cases hi : i.val < a.val
      · have hb : i.val < b.val := hi.trans hab
        simp [hφ, hi, hb]
      · simp [hφ, hi]
    have hle : p a ≤ p b := by
      intro f hf
      change φ a f = 0 at hf
      change φ b f = 0
      calc
        φ b f = φ b (φ a f) := DFunLike.congr_fun hc.symm f
        _ = 0 := by rw [hf, map_zero]
    refine lt_of_le_of_ne hle ?_
    intro hab'
    let j : Fin r := ⟨a.val, by omega⟩
    have hjb : j.val < b.val := hab
    have hj : X j ∈ (p b).asIdeal := by
      change φ b (X j) = 0
      simp [hφ, hjb]
    rw [← hab'] at hj
    change φ a (X j) = 0 at hj
    have hja : ¬ j.val < a.val := Nat.lt_irrefl a.val
    exact X_ne_zero j (by simpa only [hφ, hja, ite_false] using hj)
  let c := LTSeries.mk r p hp
  have hc : (p (Fin.last r)).asIdeal = RingHom.ker (aeval (R := k) (0 : Fin r → k)).toRingHom := by
    have he : φ (Fin.last r) =
        (Algebra.ofId k R).comp (aeval (R := k) (0 : Fin r → k)) := by
      apply MvPolynomial.algHom_ext
      intro i
      change φ (Fin.last r) (X i) = algebraMap k R ((aeval (R := k) (0 : Fin r → k)) (X i))
      rw [hφ, MvPolynomial.aeval_X]
      simp [i.isLt]
    ext f
    change φ (Fin.last r) f = 0 ↔ (aeval (R := k) (0 : Fin r → k)) f = 0
    rw [he]
    change C ((aeval (R := k) (0 : Fin r → k)) f) = 0 ↔ _
    exact map_eq_zero_iff _ (C_injective _ _)
  have hl : (r : ℕ∞) ≤ Order.height (p (Fin.last r)) := Order.length_le_height_last (p := c)
  rwa [← PrimeSpectrum.height_eq_orderHeight, hc] at hl

/-- At least `r` polynomials in `r` variables over an algebraically closed field are
needed to cut out the origin set-theoretically. -/
theorem le_card_of_polynomials_zeroLocus_origin {k : Type*} [Field k] [IsAlgClosed k]
    {r t : ℕ} (f : Fin t → MvPolynomial (Fin r) k)
    (h : zeroLocus k (Ideal.span (Set.range f)) = {0}) : r ≤ t := by
  classical
  let I := Ideal.span (Set.range f)
  let p := RingHom.ker (aeval (R := k) (0 : Fin r → k)).toRingHom
  have hp : p.IsPrime := RingHom.ker_isPrime _
  have hr : I.radical = p := by
    rw [← vanishingIdeal_zeroLocus_eq_radical (K := k), h]
    ext g
    simp [p, mem_vanishingIdeal_singleton_iff, RingHom.mem_ker]
  have hmin : p ∈ I.minimalPrimes := by
    refine ⟨⟨hp, I.le_radical.trans hr.le⟩, ?_⟩
    intro q hq hle
    exact hr.ge.trans (hq.1.radical_le_iff.2 hq.2)
  let s := Finset.univ.image f
  have hs : (s : Set (MvPolynomial (Fin r) k)) = Set.range f := by
    ext x
    simp [s]
  have hmin' : p ∈ (Ideal.span (s : Set (MvPolynomial (Fin r) k))).minimalPrimes := by
    rwa [hs]
  have hcard : s.card ≤ t := Finset.card_image_le.trans (by simp)
  have ht : (r : ℕ∞) ≤ t :=
    (nat_le_height_origin (k := k) r).trans
      ((Ideal.height_le_card_of_mem_minimalPrimes_span_finset hmin').trans (by exact_mod_cast hcard))
  exact_mod_cast ht

end Fpt.MilneConstant

