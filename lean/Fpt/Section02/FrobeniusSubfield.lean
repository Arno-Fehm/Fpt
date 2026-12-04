import Fpt.Section01.HeightDepth
import Fpt.Section01.SeparatingMap
import Fpt.Section02.PowerGeometry
import Mathlib.FieldTheory.PurelyInseparable.Basic

/-! The Frobenius subfield and the changes in height and ramification in §2.6,
Remark 2.23. The isomorphism sends the usual parameter to its `p^d`-th power
and acts on the finite constant field by the same Frobenius automorphism. -/

namespace Fpt.FrobeniusSubfield

variable (k : Type) [Field k] [Finite k] (p : ℕ) [Fact p.Prime] [CharP k p] (d : ℕ)

/-- The subfield of all `p^d`-th powers, as an extension of the original constants. -/
noncomputable def powerField : IntermediateField k (RatFunc k) :=
  (iterateFrobenius (RatFunc k) p d).fieldRange.toIntermediateField fun a => by
    obtain ⟨c,hc⟩ := (PerfectRing.bijective_frobenius (R := k) (p := p^d)).surjective a
    change c^(p^d) = a at hc
    exact ⟨RatFunc.C c, by change (RatFunc.C c : RatFunc k)^(p^d) = RatFunc.C a
                           rw [← map_pow,hc]⟩

theorem mem_powerField (y : RatFunc k) :
    y ∈ powerField k p d ↔ ∃ x : RatFunc k, x^(p^d) = y := Iff.rfl

theorem purelyInseparable : IsPurelyInseparable (powerField k p d) (RatFunc k) :=
  (isPurelyInseparable_iff_pow_mem _ p).mpr fun x => ⟨d,⟨x^(p^d),⟨x,rfl⟩⟩,rfl⟩

/-- An Artin–Schreier witness over the field of powers descends to that field. -/
theorem artinSchreier_witness {x : RatFunc k} (hx : x^p-x ∈ powerField k p d) :
    x ∈ powerField k p d := by
  have h : ∀ j : ℕ, x^(p^j)-x ∈ powerField k p d := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
      have hpow : (x^(p^j)-x)^p ∈ powerField k p d := pow_mem ih p
      have ht := (powerField k p d).add_mem hpow hx
      rw [pow_succ,pow_mul]
      simpa only [sub_pow_char,sub_add_sub_cancel] using ht
  have ht := (powerField k p d).sub_mem (show x^(p^d) ∈ powerField k p d from ⟨x,rfl⟩) (h d)
  simpa using ht

theorem powerField_eq_adjoin :
    powerField k p d = IntermediateField.adjoin k {(RatFunc.X : RatFunc k)^(p^d)} := by
  let E := IntermediateField.adjoin k {(RatFunc.X : RatFunc k)^(p^d)}
  let L : IntermediateField k (RatFunc k) :=
    (E.toSubfield.comap (iterateFrobenius (RatFunc k) p d)).toIntermediateField fun a => by
      change (RatFunc.C a : RatFunc k)^(p^d) ∈ E
      rw [← map_pow]
      exact E.algebraMap_mem _
  have hX : (RatFunc.X : RatFunc k) ∈ L :=
    IntermediateField.subset_adjoin k _ (Set.mem_singleton _)
  have hL : ⊤ ≤ L := by
    rw [← RatFunc.adjoin_X]
    exact IntermediateField.adjoin_le_iff.mpr (Set.singleton_subset_iff.mpr hX)
  apply le_antisymm
  · intro y hy
    obtain ⟨x,rfl⟩ := (mem_powerField k p d y).mp hy
    exact hL (show x ∈ (⊤ : IntermediateField k (RatFunc k)) from trivial)
  · apply IntermediateField.adjoin_le_iff.mpr
    exact Set.singleton_subset_iff.mpr ⟨RatFunc.X,rfl⟩

/-- The rational presentation fixing every element of the constant field. -/
noncomputable def rationalPresentation : RatFunc k ≃ₐ[k] powerField k p d :=
  (RatFunc.algEquivOfTranscendental ((RatFunc.X : RatFunc k)^(p^d))
    (RatFunc.transcendental_X.pow (pow_pos (Fact.out : p.Prime).pos d))).trans
      (IntermediateField.equivOfEq (powerField_eq_adjoin k p d).symm)

@[simp] theorem rationalPresentation_X :
    ((rationalPresentation k p d RatFunc.X : powerField k p d) : RatFunc k) = RatFunc.X^(p^d) := by
  exact RatFunc.algEquivOfTranscendental_X ((RatFunc.X : RatFunc k)^(p^d))
    (RatFunc.transcendental_X.pow (pow_pos (Fact.out : p.Prime).pos d))

theorem extensionDegree : Module.finrank (powerField k p d) (RatFunc k) = p^d := by
  rw [powerField_eq_adjoin,← height_eq_finrank,height_pow]
  simp [height]

/-- Frobenius identifies the rational function field with its field of powers. -/
noncomputable def powerEquiv : RatFunc k ≃+* powerField k p d :=
  let φ := iterateFrobenius (RatFunc k) p d
  let f : RatFunc k →+* powerField k p d :=
    { toFun := fun x => ⟨φ x,⟨x,rfl⟩⟩
      map_zero' := Subtype.ext φ.map_zero
      map_one' := Subtype.ext φ.map_one
      map_add' := fun x y => Subtype.ext (φ.map_add x y)
      map_mul' := fun x y => Subtype.ext (φ.map_mul x y) }
  RingEquiv.ofBijective f ⟨f.injective, fun y => by
    obtain ⟨x,hx⟩ := y.property
    exact ⟨x,Subtype.ext hx⟩⟩

@[simp] theorem coe_powerEquiv (x : RatFunc k) :
    ((powerEquiv k p d x : powerField k p d) : RatFunc k) = x^(p^d) := rfl

theorem coe_powerEquiv_C (a : k) :
    ((powerEquiv k p d (RatFunc.C a) : powerField k p d) : RatFunc k) = RatFunc.C (a^(p^d)) :=
  (map_pow RatFunc.C a (p^d)).symm

/-- The height in the rational presentation with parameter `X^(p^d)`. -/
noncomputable def intrinsicHeight (y : powerField k p d) : ℕ :=
  Fpt.height ((powerEquiv k p d).symm y)

theorem height_include (y : powerField k p d) :
    Fpt.height (y : RatFunc k) = p^d * intrinsicHeight k p d y := by
  obtain ⟨x,rfl⟩ := (powerEquiv k p d).surjective y
  simp [intrinsicHeight,Fpt.height_pow]

theorem intrinsicHeight_eq_finrank (y : powerField k p d) :
    intrinsicHeight k p d y = Module.finrank (IntermediateField.adjoin k {y}) (powerField k p d) := by
  let E := powerField k p d
  let A := IntermediateField.adjoin k {y}
  let : Algebra A (RatFunc k) := ((algebraMap E (RatFunc k)).comp (algebraMap A E)).toAlgebra
  let : IsScalarTower A E (RatFunc k) := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have ha : Module.finrank A (RatFunc k) = Fpt.height (y : RatFunc k) := by
    rw [height_eq_finrank,← IntermediateField.lift_adjoin_simple k E y]
    exact Algebra.finrank_eq_of_equiv_equiv (IntermediateField.liftAlgEquiv A).toRingEquiv
      (RingEquiv.refl _) rfl
  have hm := Module.finrank_mul_finrank A E (RatFunc k)
  rw [ha,height_include k p d y,extensionDegree k p d,mul_comm] at hm
  exact (Nat.mul_left_cancel (pow_pos (Fact.out : p.Prime).pos d) hm).symm

theorem g_powerEquiv (Q : ℕ) (x : RatFunc k) :
    g Q (powerEquiv k p d x) = powerEquiv k p d (g Q x) := by simp [g]

theorem g_height (Q : ℕ) (hQ : 1<Q) (x : RatFunc k) :
    intrinsicHeight k p d (g Q (powerEquiv k p d x)) = Q * Fpt.height x := by
  rw [g_powerEquiv]
  simp [intrinsicHeight,height_g x hQ]

theorem g_separating {Q : ℕ} (hQp : IsPower p Q) (hQ : 1<Q) {x : RatFunc k}
    (hx : ¬HasRootAtDepth p x 1) :
    ¬∃ w : powerField k p d, w^p = g Q (powerEquiv k p d x) := by
  rintro ⟨w,hw⟩
  obtain ⟨v,rfl⟩ := (powerEquiv k p d).surjective w
  rw [g_powerEquiv,← map_pow] at hw
  have hv := (powerEquiv k p d).injective hw
  apply Power.base_separating hQp hQ false hx
  exact ⟨v,by simpa [Power.base] using hv⟩

/-- A function with no p-th root in the field of powers defines a separable
map on its rational curve. -/
theorem separable_map_of_no_root {y : powerField k p d}
    (hy : ¬∃ w : powerField k p d, w^p = y) :
    Algebra.IsSeparable (IntermediateField.adjoin k {y}) (powerField k p d) := by
  let e := rationalPresentation k p d
  let x := e.symm y
  have hx : ¬HasRootAtDepth p x 1 := by
    rintro ⟨w,hw⟩
    exact hy ⟨e w,by rw [← map_pow,show w^p=x by simpa using hw,e.apply_symm_apply y]⟩
  let : Algebra.IsSeparable (IntermediateField.adjoin k {x}) (RatFunc k) :=
    isSeparable_of_no_pth_root hx
  have hmap : (IntermediateField.adjoin k {x}).map e.toAlgHom =
      IntermediateField.adjoin k {y} := by simp [IntermediateField.adjoin_map,x]
  let a := ((IntermediateField.adjoin k {x}).equivMap e.toAlgHom).trans
    (IntermediateField.equivOfEq hmap)
  exact Algebra.IsSeparable.of_equiv_equiv a.toRingEquiv e.toRingEquiv rfl

theorem parameter_and_g_separable {Q : ℕ} (hQp : IsPower p Q) (hQ : 1<Q) {x : RatFunc k}
    (hx : ¬HasRootAtDepth p x 1) :
    Algebra.IsSeparable (IntermediateField.adjoin k {powerEquiv k p d x}) (powerField k p d) ∧
      Algebra.IsSeparable (IntermediateField.adjoin k {g Q (powerEquiv k p d x)}) (powerField k p d) := by
  refine ⟨separable_map_of_no_root k p d ?_,separable_map_of_no_root k p d (g_separating k p d hQp hQ hx)⟩
  rintro ⟨w,hw⟩
  obtain ⟨v,rfl⟩ := (powerEquiv k p d).surjective w
  rw [← map_pow] at hw
  exact hx ⟨v,by simpa using (powerEquiv k p d).injective hw⟩

/-- The normalized place of the rational presentation with parameter `X^(p^d)`. -/
noncomputable def normalizedPlace (P : Place k) :
    Valuation (powerField k p d) (WithZero (Multiplicative ℤ)) :=
  P.val.comap (powerEquiv k p d).symm.toRingHom

@[simp] theorem normalizedPlace_power (P : Place k) (x : RatFunc k) :
    normalizedPlace k p d P (powerEquiv k p d x) = P.val x :=
  congrArg P.val ((powerEquiv k p d).symm_apply_apply x)

theorem g_regular_iff (Q : ℕ) (hQ : 1<Q) (P : Place k) (y : powerField k p d) :
    normalizedPlace k p d P (g Q y) ≤ 1 ↔ normalizedPlace k p d P y ≤ 1 := by
  obtain ⟨x,rfl⟩ := (powerEquiv k p d).surjective y
  rw [g_powerEquiv,normalizedPlace_power,normalizedPlace_power]
  constructor
  · intro h
    exact Power.regular_parameter_of_base hQ false (by simpa [Power.base,Place.Regular] using h)
  · intro h
    exact P.val.map_sub_le (by rw [map_pow]; exact pow_le_one₀ zero_le h) h

theorem place_include (P : Place k) (y : powerField k p d) :
    P.val (y : RatFunc k) = normalizedPlace k p d P y ^ (p^d) := by
  obtain ⟨x,rfl⟩ := (powerEquiv k p d).surjective y
  simp

theorem extension_unique (P : Place k) (w : Valuation (RatFunc k) (WithZero (Multiplicative ℤ)))
    (hw : ∀ y : powerField k p d, w (y : RatFunc k) = normalizedPlace k p d P y ^ (p^d)) :
    w = P.val := by
  ext x
  have hx := hw (powerEquiv k p d x)
  rw [coe_powerEquiv,map_pow,normalizedPlace_power] at hx
  exact (pow_left_inj₀ zero_le zero_le (pow_ne_zero _ (Fact.out : p.Prime).ne_zero)).mp hx

theorem exists_uniformizer (P : Place k) :
    ∃ y : powerField k p d, normalizedPlace k p d P y = WithZero.exp (-1 : ℤ) := by
  classical
  suffices ∃ x : RatFunc k, P.val x = WithZero.exp (-1 : ℤ) by
    obtain ⟨x,hx⟩ := this
    exact ⟨powerEquiv k p d x, by simpa using hx⟩
  cases P with
  | none => exact ⟨1 / RatFunc.X, RatFunc.inftyValuation.X_inv k⟩
  | some ν => exact ν.valuation_exists_uniformizer (RatFunc k)

/-- The ramification index at every closed point is exactly `p^d`. -/
theorem ramificationIndex (P : Place k) (e : ℕ) :
    (∀ y : powerField k p d, P.val (y : RatFunc k) = normalizedPlace k p d P y ^ e) ↔
      e = p^d := by
  constructor
  · intro he
    obtain ⟨y,hy⟩ := exists_uniformizer k p d P
    have h := he y
    rw [place_include k p d P y,hy,← WithZero.exp_nsmul,← WithZero.exp_nsmul,
      WithZero.exp_inj] at h
    have hz : (e : ℤ) = ((p^d : ℕ) : ℤ) := by simpa [nsmul_eq_mul] using h.symm
    exact_mod_cast hz
  · rintro rfl
    exact place_include k p d P

/-- A pole of order prime to `ℓ` retains this property under the inclusion. -/
theorem pole_include {ℓ m : ℕ} (hpℓ : p.Coprime ℓ) (hmℓ : m.Coprime ℓ) (hm : 0<m)
    (P : Place k) (y : powerField k p d)
    (hy : normalizedPlace k p d P y = WithZero.exp (m : ℤ)) :
    P.PoleOfOrder (y : RatFunc k) (p^d*m) ∧ (p^d*m).Coprime ℓ := by
  refine ⟨⟨Nat.mul_pos (pow_pos (Fact.out : p.Prime).pos _) hm,?_⟩,
    (hpℓ.pow_left _).mul_left hmℓ⟩
  rw [place_include k p d P y,hy,← WithZero.exp_nsmul]
  congr 1

end Fpt.FrobeniusSubfield
