import Fpt.Section01.Notation
import Mathlib.RingTheory.AdicCompletion.Topology
import Mathlib.RingTheory.Henselian
import Mathlib.RingTheory.Valuation.Integers
import Mathlib.Topology.Algebra.Valued.WithVal

/-! The complete discrete valuation field at an arbitrary closed point,
including infinity. Its ring of integers has the uniformizer-adic topology,
so the simple-root form of Hensel's lemma applies. -/

namespace Fpt.CompletedPlace
open Polynomial Filter Topology
noncomputable section

abbrev Γ := WithZero (Multiplicative ℤ)
variable {k : Type} [Field k]

abbrev FieldAt (P : Place k) := P.val.Completion

def inclusion (P : Place k) : RatFunc k →+* FieldAt P :=
  UniformSpace.Completion.coeRingHom.comp (WithVal.equiv P.val).symm.toRingHom

@[simp] theorem value_inclusion (P : Place k) (x : RatFunc k) :
    Valued.v (inclusion P x) = P.val x :=
  Valued.valuedCompletion_apply (WithVal.toVal P.val x)

theorem uniformizer (P : Place k) : ∃ x : FieldAt P, Valued.v x=WithZero.exp (-1 : ℤ) := by
  classical
  suffices ∃ x : RatFunc k, P.val x=WithZero.exp (-1 : ℤ) by
    obtain ⟨x,hx⟩ := this
    exact ⟨inclusion P x,by simpa using hx⟩
  cases P with
  | none => exact ⟨1/RatFunc.X,RatFunc.inftyValuation.X_inv k⟩
  | some ν => exact ν.valuation_exists_uniformizer (RatFunc k)

section Valued
variable (K : Type*) [Field K] [Valued K Γ]
abbrev integers : Subring K := (Valued.v : Valuation K Γ).integer
local notation "v" => (Valued.v : Valuation K Γ)
local notation "O" => integers K

private theorem uniformizer_ideal_mem (π : O) (n : ℕ) (x : O) :
    x ∈ (Ideal.span ({π} : Set O))^n ↔ v (x : K) ≤ v ((π:K)^n) := by
  rw [Ideal.span_singleton_pow,Ideal.mem_span_singleton, (Valuation.integer.integers v).dvd_iff_le]
  rfl

private theorem integers_adic (π : O) (hπ : v (π:K) = WithZero.exp (-1 : ℤ)) :
    IsAdic (Ideal.span ({π} : Set O)) := by
  let I := Ideal.span ({π} : Set O)
  have hπ₀ : (π:K) ≠ 0 := by intro h; rw [h,map_zero] at hπ; exact WithZero.exp_ne_zero hπ.symm
  rw [isAdic_iff]
  constructor
  · intro n
    have hor := Valued.isOpen_closedBall K (r := (v).restrict ((π:K)^n))
      ((map_ne_zero (v).restrict).mpr (pow_ne_zero _ hπ₀))
    have h := hor.preimage (continuous_subtype_val (p := fun x : K => x∈O))
    convert h using 1
    ext x
    exact (uniformizer_ideal_mem K π n x).trans (v).restrict_le_iff.symm
  · intro s hs
    rw [nhds_subtype_eq_comap] at hs
    obtain ⟨γ,_,hball⟩ := ((Valued.hasBasis_nhds_zero K Γ).comap
      (fun x : O => (x:K))).mem_iff.mp hs
    let g := MonoidWithZeroHom.ValueGroup₀.embedding (f := (v : K →*₀ Γ)) (γ : (v).ValueGroup₀)
    have hg : g ≠ 0 := (_root_.map_ne_zero _).mpr (Units.ne_zero γ)
    let n := (WithZero.log g).natAbs + 1
    refine ⟨n,fun x hx => hball ?_⟩
    change (v).restrict (x : K) < _
    rw [(v).restrict_lt_iff_lt_embedding]
    apply ((uniformizer_ideal_mem K π n x).mp hx).trans_lt
    change v ((π:K)^n)<g
    rw [map_pow,hπ,← WithZero.exp_nsmul,← WithZero.exp_log hg,WithZero.exp_lt_exp]
    simp only [nsmul_eq_mul,mul_neg,mul_one]
    dsimp [n]
    omega

/-- Simple roots lift in every complete field with a normalized discrete
valuation. The conclusion records a root and its congruence to the input. -/
theorem hensel [CompleteSpace K] (hπ : ∃ x : K, v x=WithZero.exp (-1 : ℤ))
    (f : Polynomial O) (hm : f.Monic) (a : O)
    (hsmall : v ((f.eval a : O) : K)<1) (hder : v ((f.derivative.eval a : O) : K)=1) :
    ∃ b : O, f.IsRoot b ∧ v ((b-a : O) : K)<1 := by
  obtain ⟨π₀,hπ₀⟩ := hπ
  let π : O := ⟨π₀,by change v π₀≤1; rw [hπ₀,WithZero.exp_le_one_iff]; decide⟩
  let I := Ideal.span ({π} : Set O)
  let : CompleteSpace O := (Valued.isClosed_integer K).completeSpace_coe
  let : IsUniformAddGroup O := (integers K).toAddSubgroup.isUniformAddGroup
  let : IsAdicComplete I O := (integers_adic K π hπ₀).isAdicComplete_iff.mpr ⟨inferInstance,inferInstance⟩
  have hmem (x : O) : x∈I ↔ v (x:K)<1 := by
    rw [show I=Ideal.span ({π} : Set O) by rfl,Ideal.mem_span_singleton,
      (Valuation.integer.integers v).dvd_iff_le]
    change v (x:K) ≤ v π₀ ↔ _
    rw [hπ₀]
    by_cases hx : v (x:K)=0
    · simp [hx]
    · rw [← WithZero.exp_log hx,WithZero.exp_le_exp,WithZero.exp_lt_one_iff]
      omega
  have hd : IsUnit (f.derivative.eval a) := (Valuation.integer.integers v).isUnit_of_one' hder
  obtain ⟨b,hb,hr⟩ := HenselianRing.is_henselian (I := I) f hm a ((hmem _).mpr hsmall)
    (hd.map (Ideal.Quotient.mk I))
  exact ⟨b,hb,(hmem _).mp hr⟩

end Valued
end
end Fpt.CompletedPlace
