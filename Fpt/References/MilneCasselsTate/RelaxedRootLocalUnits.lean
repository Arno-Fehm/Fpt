import Fpt.References.MilneSelmer.ValuationCenter
import Fpt.References.MilneSelmer.SpectralCenter
import Fpt.References.MilneSelmer.UnramifiedParityGlobal
import Fpt.References.MilneTate.FunctionFieldPlaces
import Nyll.AlgebraicCurves.Places.ValuationRings.OverDVR
import Nyll.ClassFieldTheory.AlgebraicFunctionFieldTheory.Idele.Cohomology.SUnits

/-! The restriction of the local spectral valuation to a global root
field is an actual place over the chosen finite base place. -/
namespace Fpt.MilneCasselsTate
open IsDedekindDomain AlgebraicCurve Fpt.CompletedPlace Fpt.MilneSelmer Fpt.MilneGoodReduction
open scoped Polynomial NNReal
noncomputable section

private theorem centered_equiv {R L Γ : Type*} [CommRing R] [IsDedekindDomain R]
    [Field L] [Algebra R L] [IsFractionRing R L] [LinearOrderedCommGroupWithZero Γ]
    {w : HeightOneSpectrum R} {v : Valuation L Γ} (h : Centered w v) :
    (w.valuation L).IsEquiv v := by
  apply (Valuation.isEquiv_iff_valuationSubring _ _).mpr
  ext x
  change w.valuation L x ≤ 1 ↔ v x ≤ 1
  constructor
  · intro hx
    obtain ⟨n,d,e⟩ := w.exists_primeCompl_mul_eq_of_integer x hx
    have vd : v (algebraMap R L (d:R)) = 1 := eq_of_le_of_not_lt (h.integral d)
      (fun hs => d.property ((h.small d).mp hs))
    have ev := congrArg v e
    rw [map_mul, vd, mul_one] at ev
    exact ev.trans_le (h.integral n)
  · intro hx
    by_contra! hgt
    have hinv : w.valuation L x⁻¹ < 1 := by rw [map_inv₀]; exact inv_lt_one_of_one_lt₀ hgt
    have hv := h.small_of_adic_small x⁻¹ hinv
    rw [map_inv₀] at hv
    have hx₀ : v x ≠ 0 := (map_ne_zero v).mpr fun e => by rw [e, map_zero] at hgt; exact (not_lt_of_ge zero_le) hgt
    exact (not_lt_of_ge hx) ((inv_lt_one₀ (pos_of_ne_zero hx₀)).mp hv)

variable {k L : Type} [Field k] [Finite k]
  [Field L] [Algebra (RatFunc k) L] [Algebra k L] [IsScalarTower k (RatFunc k) L]
  [FiniteDimensional (RatFunc k) L] [Algebra.IsSeparable (RatFunc k) L]
  (ν : FinitePlace k)
local notation "K" => RatFunc k
local notation "Kv" => Completion ν
local notation "Ks" => SeparableClosure Kv

/-- An embedding over the finite completion induces a place in the
corresponding root-field fibre, with its spectral units identified. -/
theorem exists_place_over_of_local_embedding (j : L →+* Ks)
    (comm : ∀ a : K, j (algebraMap K L a) = algebraMap Kv Ks (inclusion (some ν : Fpt.Place k) a)) :
    ∃ w : AlgebraicCurve.Place k L, w.restrict K = MilneTate.curvePlace k (some ν) ∧
      ∀ u : Lˣ, w.ord (u : L) = 0 ↔ localAbsoluteVal ν (j (u : L)) = 1 := by
  let A := k[X]
  let : Algebra A L := ((algebraMap K L).comp (algebraMap A K)).toAlgebra
  let : IsScalarTower A K L := IsScalarTower.of_algebraMap_eq' rfl
  let : IsScalarTower k A L := IsScalarTower.of_algebraMap_eq fun a => by
    change algebraMap k L a = algebraMap K L (algebraMap A K (algebraMap k A a))
    rw [← IsScalarTower.algebraMap_apply k A K, IsScalarTower.algebraMap_apply k K L]
  let O := integralClosure A L
  let : IsIntegralClosure O A L := integralClosure.isIntegralClosure A L
  let : IsDedekindDomain O := IsIntegralClosure.isDedekindDomain A K L O
  let : IsFractionRing O L := integralClosure.isFractionRing_of_finite_extension K L
  let v := (localAbsoluteVal ν).comap j
  have base (f : A) :
      v (algebraMap A L f) ≤ 1 ∧ (v (algebraMap A L f) < 1 ↔ f ∈ ν.asIdeal) := by
    have b := localAbsoluteVal_extends ν (polynomialMap (some ν) f)
    rw [show v (algebraMap A L f) = localAbsoluteVal ν
      (algebraMap Kv Ks (polynomialMap (some ν) f)) from
      congrArg (localAbsoluteVal ν) (comm (algebraMap A K f))]
    refine ⟨b.1.mpr (integralMap ν f).property, ?_⟩
    exact (lt_iff_le_and_ne.trans ((and_congr b.1 (not_congr b.2)).trans
      lt_iff_le_and_ne.symm)).trans
      ((value_poly_small ν f).trans Ideal.Quotient.eq_zero_iff_mem)
  let baseMap : A →+* v.integer := (algebraMap A L).codRestrict _ fun f => (base f).1
  let : Algebra A v.integer := baseMap.toAlgebra
  let : IsScalarTower A v.integer L := IsScalarTower.of_algebraMap_eq' rfl
  have hi (z : O) : v (z:L) ≤ 1 :=
    (Valuation.integer.integers v).isIntegral_iff_v_le_one.mp z.property.tower_top
  let incl : O →+* v.integer := (algebraMap O L).codRestrict _ hi
  let ρ := (IsLocalRing.residue v.integer).comp incl
  let Q := RingHom.ker ρ
  have mem (z : O) : z ∈ Q ↔ v (z:L) < 1 := by
    change IsLocalRing.residue v.integer (incl z) = 0 ↔ _
    rw [IsLocalRing.residue_eq_zero_iff, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff,
      Valuation.Integer.not_isUnit_iff_valuation_lt_one]
    rfl
  have contract : Q.under A = ν.asIdeal := Ideal.ext (fun a =>
    (mem (algebraMap A O a)).trans (base a).2)
  have hQ : Q ≠ ⊥ := by
    intro hz
    rw [hz, Ideal.under_def, Ideal.comap_bot_of_injective _] at contract
    · exact ν.ne_bot contract.symm
    · intro a b e
      apply IsFractionRing.injective A K
      apply (algebraMap K L).injective
      exact congrArg (fun z : O => (z:L)) e
  let q : HeightOneSpectrum O := ⟨Q, RingHom.ker_isPrime ρ, hQ⟩
  let w : AlgebraicCurve.Place k L := AlgebraicCurve.Place.ofHeightOneSpectrum q
  have eqv : (q.valuation L).IsEquiv v := centered_equiv (w := q) ⟨hi, fun z => (mem z).symm⟩
  have hval : w.toValuationSubring = v.valuationSubring :=
    (Valuation.isEquiv_iff_valuationSubring _ _).mp eqv
  refine ⟨w, ?_, fun u => ?_⟩
  · apply AlgebraicCurve.Place.ext
    rw [AlgebraicCurve.Place.restrict_toValuationSubring, hval]
    have eqb : (ν.valuation K).IsEquiv (v.comap (algebraMap K L)) :=
      centered_equiv ⟨fun f => (base f).1, fun f => (base f).2⟩
    exact ((Valuation.isEquiv_iff_valuationSubring _ _).mp eqb).symm
  · exact (w.ord_eq_zero_iff_adicValuation_eq_one u.ne_zero).trans
      ((w.isEquiv_adicValuation_of_valuationSubring_eq hval.symm).eq_one_iff_eq_one.symm)

variable [CharP k 3]

/-- Inertia fixes all conjugates of a square root of an S-unit once none
of the places above the finite base place belongs to S. -/
theorem inertia_fixes_conjugate_of_supportedUnit
    (L : IntermediateField K (SeparableClosure K))
    [FiniteDimensional K L] (T : Finset (AlgebraicCurve.Place k L))
    (outside : ∀ w ∈ T, w.restrict K ≠ MilneTate.curvePlace k (some ν))
    (u : FunctionField.SUnits.units k L T) (t : SeparableClosure K)
    (ht : t ^ 2 = (u.val.val : SeparableClosure K))
    (σ : Gal(SeparableClosure K/K)) (g : absoluteInertia ν)
    (fixes : ∀ x : L, placeRestriction ν g.val (σ x) = σ x) :
    placeRestriction ν g.val (σ t) = σ t := by
  let i := inclusion (some ν : Fpt.Place k)
  let : Algebra K Kv := i.toAlgebra
  let : Algebra K Ks := ((algebraMap Kv Ks).comp i).toAlgebra
  obtain ⟨j,hj⟩ := fieldRestriction_embedding i
  let e := (j.toRingHom.comp σ.toRingHom).comp L.val.toRingHom
  have comm (a : K) : e (algebraMap K L a) = algebraMap Kv Ks (i a) := by
    change j (σ (L.val (algebraMap K L a))) = _
    rw [L.val.commutes, σ.commutes]
    exact j.commutes a
  obtain ⟨w, hw, hval⟩ := exists_place_over_of_local_embedding ν e comm
  have hn : w ∉ T := fun h => outside w h hw
  have hv := (hval u.val).mp (u.property w hn)
  let E : IntermediateField Kv Ks := localSpan e
  let : FiniteDimensional Kv E := finite_localSpan ν e comm
  let f : L →+* E := intoLocalSpan e
  let uE := Units.map f.toMonoidHom u.val
  have vu : subfieldVal ν E uE.val = 1 := by
    apply NNReal.eq
    rw [subfieldVal_spectral, ← localAbsoluteVal_spectral]
    exact congrArg (fun x : ℝ≥0 => (x : ℝ)) hv
  have hroot : (j (σ t)) ^ 2 = (uE.val : Ks) := by
    rw [← map_pow, ← map_pow, ht]
    rfl
  have gf : g.val ∈ E.fixingSubgroup := by
    apply (IntermediateField.mem_fixingSubgroup_iff E g.val).mpr
    intro x hx
    induction hx using IntermediateField.adjoin_induction with
    | mem y hy =>
        obtain ⟨a,rfl⟩ := hy
        exact (hj g.val (σ a)).symm.trans (congrArg j (fixes a))
    | algebraMap a => exact g.val.commutes a
    | add a b _ _ ha hb => simp only [map_add, ha, hb]
    | mul a b _ _ ha hb => simp only [map_mul, ha, hb]
    | inv a _ ha => simp only [map_inv₀, ha]
  have h := inertia_fixes_unit_root ν E uE vu (j (σ t)) hroot ⟨g.val,gf⟩ g.property
  exact j.injective ((hj g.val (σ t)).trans h)

end
end Fpt.MilneCasselsTate
