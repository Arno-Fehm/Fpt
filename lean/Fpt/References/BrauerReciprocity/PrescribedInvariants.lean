import Fpt.References.BrauerReciprocity.GlobalSum
import Nyll.AlgebraicCurves.Places.Rational.FiniteOrder

/-! A finitely supported family of local Brauer classes on the rational function
field comes from a global class if and only if its invariants sum to zero. -/
namespace Fpt.BrauerReciprocity
open Fpt.PoonenStoll Fpt.PoonenStoll.HomogeneousSpace Fpt.CompletedPlace Fpt.MilneTate
open Fpt.MilneTate.BrauerLocal Fpt.MilneTate.BrauerStage FunctionField
open scoped DirectSum Polynomial
noncomputable section
attribute [local instance] Classical.decEq
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 150000
variable {k : Type} [Field k] [Finite k]
local notation "K" => RatFunc k
local notation "R" => normalizedReciprocity k
local notation "Br" => fun p : Fpt.Place k => Brauer.Group (FieldAt p)

/-- A cyclic algebra split by constants can realize an arbitrary invariant at
one finite place, with zero invariant at every other finite place. -/
theorem exists_single_finite_invariant (v : FinitePlace k) (s : QModZ) :
    ∃ c : Brauer.Group K, (∀ w : FinitePlace k, w ≠ v →
      placeInvariant (some w) (Brauer.restriction (inclusion (some w)) c) = 0) ∧
      placeInvariant (some v) (Brauer.restriction (inclusion (some v)) c) = s := by
  let g := Submodule.IsPrincipal.generator v.asIdeal
  have hg : Prime g := Submodule.IsPrincipal.prime_generator_of_isPrime v.asIdeal v.ne_bot
  have hv : v.asIdeal = Ideal.span {g} := (Ideal.span_singleton_generator _).symm
  let a := Units.mk0 (algebraMap k[X] K g) (RatFunc.algebraMap_ne_zero hg.ne_zero)
  let d := (curvePlace k (some v)).deg
  have hd : d ≠ 0 := by
    change (AlgebraicCurve.Place.ofHeightOneSpectrum («K» := k) (F := K) v).deg ≠ 0
    rw [AlgebraicCurve.RationalFunctionField.deg_ofHeightOneSpectrum k hv]
    exact (Polynomial.natDegree_pos_iff_degree_pos.mpr (Polynomial.degree_pos_of_irreducible hg.irreducible)).ne'
  obtain ⟨q, rfl⟩ := QuotientAddGroup.mk'_surjective (AddSubgroup.zmultiples (1:ℚ)) s
  let t := q / d
  let n := t.den
  letI : NeZero n := ⟨t.den_nz⟩
  let c := inflation (fullConstantDegreeStage k K (SeparableClosure K) n)
    (constantFrobeniusClass k K n (.ofMul a))
  refine ⟨t.num • c, ?_, ?_⟩
  · intro w hw
    have ord : (curvePlace k (some w)).ord (a : K) = 0 := by
      by_contra hn
      have mem := (AlgebraicCurve.Place.ord_ofHeightOneSpectrum_ne_zero_iff
        («K» := k) (F := K) w hg.ne_zero).mp hn
      have le : v.asIdeal ≤ w.asIdeal := hv ▸ (Ideal.span_singleton_le_iff_mem w.asIdeal).mpr mem
      exact hw (IsDedekindDomain.HeightOneSpectrum.ext (v.isMaximal.eq_of_le w.isPrime.ne_top le).symm)
    rw [map_zsmul, map_zsmul, constantClass_local_value n a, ord, zero_mul, zero_smul, smul_zero]
  · have ord : (curvePlace k (some v)).ord (a : K) = 1 :=
      AlgebraicCurve.RationalFunctionField.ord_ofHeightOneSpectrum_of_span v hg.ne_zero hv
    rw [map_zsmul, map_zsmul, constantClass_local_value n a, ord, one_mul]
    let π := QuotientAddGroup.mk' (AddSubgroup.zmultiples (1 : ℚ))
    change t.num • (d : ℤ) • π (1 / (n : ℚ)) = π q
    rw [← map_zsmul, ← map_zsmul]
    apply congrArg π
    simp only [zsmul_eq_mul, Int.cast_natCast]
    have ht := Rat.num_div_den t
    have hd' : (d : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hd
    calc
      _ = ((t.num : ℚ) / t.den) * d := by dsimp [n]; ring
      _ = t * d := by rw [ht]
      _ = q := div_mul_cancel₀ _ hd'

section LocalFamilies

variable {V A : Type*} [addDec : DecidableEq (Option V)] [AddCommGroup A] {B : Option V → Type*} [∀ p, AddCommGroup (B p)]
  (loc : A →+ ⨁ p, B p) (inv : ∀ p, B p →+ QModZ)

/-- Finite direct sums of single-place constructions prescribe every finite component. -/
private theorem match_finite (single : ∀ v b, ∃ a : A, ∀ w : V,
    loc a (some w) = DirectSum.of B (some v) b (some w)) (x : ⨁ p, B p) :
    ∃ a : A, ∀ w : V, loc a (some w) = x (some w) := by
  induction x using DirectSum.induction_on with
  | zero => exact ⟨0, by simp⟩
  | of p b =>
    cases p with
    | none => exact ⟨0, fun w => by rw [map_zero, DirectSum.of_eq_of_ne _ _ _ (by simp)]; rfl⟩
    | some v => exact single v b
  | add x y hx hy =>
    obtain ⟨a, ha⟩ := hx
    obtain ⟨b, hb⟩ := hy
    exact ⟨a+b, fun w => by rw [map_add]; exact congrArg₂ (· + ·) (ha w) (hb w)⟩

private theorem exact_of_match (recip : ∀ a, DirectSum.toAddMonoid inv (loc a) = 0)
    (inj : Function.Injective (inv none))
    (matchFinite : ∀ x : (⨁ p, B p), ∃ a : A, ∀ w : V, loc a (some w) = x (some w))
    (x : ⨁ p, B p) : (∃ c, loc c = x) ↔ DirectSum.toAddMonoid inv x = 0 := by
  refine ⟨fun ⟨c, h⟩ => h ▸ recip c, fun hx => ?_⟩
  obtain ⟨c, hc⟩ := matchFinite x
  let y := x - loc c
  have hsingle : y = DirectSum.of B none (y none) := by
    apply DFinsupp.ext
    intro p
    cases p with
    | none => exact (DirectSum.of_eq_same (β := B) none (y none)).symm
    | some w =>
      rw [DirectSum.of_eq_of_ne _ _ _ (by simp)]
      exact sub_eq_zero.mpr (hc w).symm
  have hy : DirectSum.toAddMonoid inv y = 0 :=
    (map_sub _ _ _).trans (sub_eq_zero.mpr (hx.trans (recip c).symm))
  rw [hsingle, DirectSum.toAddMonoid_of] at hy
  have hzero : y none = 0 := inj (hy.trans (map_zero _).symm)
  exact ⟨c, (sub_eq_zero.mp (hsingle.trans (by rw [hzero, map_zero]))).symm⟩

end LocalFamilies

private theorem single_finite_component (v : FinitePlace k) (b : Br (some v)) :
    ∃ c : Brauer.Group K, ∀ w : FinitePlace k,
      (R).localize c (some w) = DirectSum.of Br (some v) b (some w) := by
  obtain ⟨c, off, hit⟩ := exists_single_finite_invariant v (placeInvariant (some v) b)
  refine ⟨c, fun w => ((R).localize_apply c (some w)).trans ?_⟩
  by_cases hw : w = v
  · subst w
    exact ((placeInvariant (some v)).injective hit).trans (DirectSum.of_eq_same (β := Br) (some v) b).symm
  · exact ((placeInvariant (some w)).injective ((off w hw).trans (map_zero _).symm)).trans
      (DirectSum.of_eq_of_ne (β := Br) (some v) (some w) b (Option.some_inj.not.mpr hw)).symm

theorem global_iff_sum_zero (x : ⨁ p : Fpt.Place k, Br p) :
    (∃ c : Brauer.Group K, (R).localize c = x) ↔ (R).total x = 0 :=
  exact_of_match (addDec := Classical.decEq _) (R).localize (R).invariant (R).reciprocity
    (by rw [normalizedReciprocity_invariant]; exact (placeInvariant none).injective)
    (match_finite (R).localize (single_finite_component (k := k))) x

end
end Fpt.BrauerReciprocity
