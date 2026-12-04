import Fpt.References.KostersTwist
import Fpt.References.RosenFunctionFieldFrobenius
import Mathlib.FieldTheory.Finite.Extension
import Mathlib.RingTheory.Adjoin.Tower
import Mathlib.RingTheory.TensorProduct.Finite
import Mathlib.RingTheory.Trace.Basic

/-! Finite-field Galois descent of the affine model in Kösters' proof
of function-field Chebotarev. -/
namespace Fpt.Rosen
noncomputable section
open scoped TensorProduct Classical
open Polynomial

/-- The evaluation functionals of the automorphisms admit a linear
combination which is one at the identity and zero elsewhere. -/
private theorem galois_interpolation (E F : Type*) [Field E] [Field F]
    [Algebra E F] [Finite F] :
    ∃ (d : ℕ) (a c : Fin d → F), ∀ g : Gal(F/E),
      (∑ i, c i * g (a i)) = if g = 1 then 1 else 0 := by
  classical
  obtain ⟨b, hb⟩ := Field.exists_primitive_element_of_finite_top E F
  have hb' : Algebra.adjoin E ({b} : Set F) = ⊤ := by
    rw [← IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic
      (IsIntegral.of_finite E b).isAlgebraic, hb]
    rfl
  have fix (g : Gal(F/E)) (hg : g b = b) : g = 1 := by
    apply AlgEquiv.coe_toAlgHom_injective
    exact AlgHom.ext_of_adjoin_eq_top hb' (by simpa [Set.EqOn] using hg)
  let Q : Polynomial F := ∏ g ∈ Finset.univ.erase (1 : Gal(F/E)), (X - C (g b))
  have evalQ (x : F) : Q.eval x = ∏ g ∈ Finset.univ.erase (1 : Gal(F/E)), (x - g b) := by
    simp only [Q, Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
  have nonzero : Q.eval b ≠ 0 := by
    rw [evalQ]
    refine Finset.prod_ne_zero_iff.mpr fun g hg => sub_ne_zero.mpr ?_
    exact fun h => (Finset.ne_of_mem_erase hg) (fix g h.symm)
  let P := C ((Q.eval b)⁻¹) * Q
  have evalP (g : Gal(F/E)) : P.eval (g b) = if g = 1 then 1 else 0 := by
    by_cases h : g = 1
    · subst g
      simp [P, nonzero]
    · have zero : Q.eval (g b) = 0 := by
        rw [evalQ, Finset.prod_eq_zero_iff]
        exact ⟨g, Finset.mem_erase.mpr ⟨h, Finset.mem_univ g⟩, sub_self _⟩
      simp [P, h, zero]
  refine ⟨P.natDegree + 1, fun i => b ^ (i : ℕ), fun i => P.coeff i, fun g => ?_⟩
  rw [← evalP]
  simp only [map_pow]
  calc
    (∑ i : Fin (P.natDegree + 1), P.coeff i * (g b)^i.val) =
        ∑ i ∈ Finset.range (P.natDegree + 1), P.coeff i * (g b)^i :=
      Fin.sum_univ_eq_sum_range (fun i : ℕ => P.coeff i * (g b)^i) _
    _ = P.eval (g b) := by
      conv_rhs => rw [P.as_sum_range_C_mul_X_pow]
      simp [Polynomial.eval_finsetSum]

section Descent
variable {E F D : Type*} [Field E] [Field F] [CommRing D] [Algebra E F] [Algebra E D]
  (act : Gal(F/E) →* (D ≃ₐ[E] D))

/-- The subalgebra fixed by a semilinear action on the coordinate ring. -/
def fixedAlgebra : Subalgebra E D where
  carrier := {x | ∀ g, act g x = x}
  zero_mem' := fun g => map_zero (act g)
  add_mem' hx hy g := by rw [map_add, hx g, hy g]
  one_mem' := fun g => map_one (act g)
  mul_mem' hx hy g := by rw [map_mul, hx g, hy g]
  algebraMap_mem' x g := (act g).commutes x

theorem fixedAlgebra_apply (x : fixedAlgebra act) (g : Gal(F/E)) :
    act g (x : D) = x := x.property g

variable [Finite F]

private def sumAction (x : D) : fixedAlgebra act :=
  ⟨∑ g : Gal(F/E), act g x, fun g => by
    rw [map_sum]
    simpa only [← AlgEquiv.mul_apply, ← map_mul, Equiv.coe_mulLeft] using
      Equiv.sum_comp (Equiv.mulLeft g) (fun h : Gal(F/E) => act h x)⟩

private theorem sumAction_add (x y : D) :
    sumAction act (x + y) = sumAction act x + sumAction act y := by
  apply Subtype.ext
  simp [sumAction, map_add, Finset.sum_add_distrib]

variable [Algebra F D] [IsScalarTower E F D]

private def fixedAlgebraMap : F ⊗[E] fixedAlgebra act →ₐ[F] D :=
  Algebra.TensorProduct.lift (Algebra.ofId F D) (fixedAlgebra act).val (fun _ _ => .all _ _)

private theorem fixedAlgebraMap_bijective [IsGalois E F]
    (semi : ∀ (g : Gal(F/E)) (t : F), act g (algebraMap F D t) = algebraMap F D (g t)) :
    Function.Bijective (fixedAlgebraMap act) := by
  classical
  let f := fixedAlgebraMap act
  have eval (t : F) (z : fixedAlgebra act) :
      f (t ⊗ₜ[E] z) = algebraMap F D t * (z : D) := by
    simp [f, fixedAlgebraMap, Algebra.TensorProduct.lift_tmul]
  obtain ⟨d, a, c, h⟩ := galois_interpolation E F
  let inv (x : D) : F ⊗[E] fixedAlgebra act :=
    ∑ i, c i ⊗ₜ[E] sumAction act (algebraMap F D (a i) * x)
  have hl (x : D) : f (inv x) = x := by
    simp only [inv, map_sum, eval, sumAction]
    simp_rw [map_mul, semi, Finset.mul_sum]
    rw [Finset.sum_comm]
    simp_rw [← mul_assoc, ← map_mul, ← Finset.sum_mul, ← map_sum, h]
    simp
  have htr (t : F) : algebraMap E F (Algebra.trace E F t) =
      ∑ g : Gal(F/E), g t := trace_eq_sum_automorphisms t
  have trace (t : F) (z : fixedAlgebra act) :
      sumAction act (algebraMap F D t * (z : D)) =
        (Algebra.trace E F t) • z := by
    apply Subtype.ext
    simp only [sumAction, map_mul, semi, fixedAlgebra_apply, Algebra.smul_def,
      Subalgebra.coe_mul, Subalgebra.coe_algebraMap]
    rw [← Finset.sum_mul, ← map_sum, ← htr, IsScalarTower.algebraMap_apply E F D]
  have hr (x : F ⊗[E] fixedAlgebra act) : inv (f x) = x := by
    induction x using TensorProduct.inductionOn with
    | tmul t z =>
      rw [eval]
      simp only [inv, ← mul_assoc, ← map_mul, trace, ← TensorProduct.smul_tmul]
      rw [← TensorProduct.sum_tmul]
      congr 1
      simp_rw [Algebra.smul_def, htr, Finset.sum_mul]
      rw [Finset.sum_comm]
      simp_rw [map_mul, mul_comm _ (c _), ← mul_assoc, ← Finset.sum_mul, h]
      simp
    | add x y hx hy =>
      rw [map_add]
      simp only [inv, mul_add, sumAction_add, TensorProduct.tmul_add, Finset.sum_add_distrib]
      exact congrArg₂ (· + ·) hx hy
  exact ⟨Function.LeftInverse.injective hr, Function.RightInverse.surjective hl⟩

/-- Base change recovers the original algebra from its semilinear
invariants. The inverse is obtained by taking translates of the
coordinate, then using Galois interpolation. -/
def fixedAlgebraBaseChange [IsGalois E F]
    (semi : ∀ (g : Gal(F/E)) (t : F), act g (algebraMap F D t) = algebraMap F D (g t)) :
    (F ⊗[E] fixedAlgebra act) ≃ₐ[F] D :=
  AlgEquiv.ofBijective _ (fixedAlgebraMap_bijective act semi)

@[simp]
theorem fixedAlgebraBaseChange_tmul [IsGalois E F]
    (semi : ∀ (g : Gal(F/E)) (t : F), act g (algebraMap F D t) = algebraMap F D (g t))
    (t : F) (a : fixedAlgebra act) :
    fixedAlgebraBaseChange act semi (t ⊗ₜ[E] a) = algebraMap F D t * (a : D) :=
  by simp [fixedAlgebraBaseChange, fixedAlgebraMap, Algebra.TensorProduct.lift_tmul]

/-- The finite constant extension is finite as a module over the
descended algebra. -/
theorem fixedAlgebra_moduleFinite [IsGalois E F]
    (semi : ∀ (g : Gal(F/E)) (t : F), act g (algebraMap F D t) = algebraMap F D (g t)) :
    Module.Finite (fixedAlgebra act) D := by
  let A := fixedAlgebra act
  let eR : A ⊗[E] F ≃+* D := (Algebra.TensorProduct.comm E A F).toRingEquiv.trans
      (fixedAlgebraBaseChange act semi).toRingEquiv
  let e : A ⊗[E] F ≃ₐ[A] D := AlgEquiv.ofRingEquiv (f := eR) (fun a => by
    change fixedAlgebraBaseChange act semi (1 ⊗ₜ[E] a) = (a : D)
    rw [fixedAlgebraBaseChange_tmul, map_one, one_mul])
  exact Module.Finite.of_surjective e.toLinearMap e.surjective

/-- Artin–Tate gives finite type of the descended algebra. -/
theorem fixedAlgebra_finiteType [IsGalois E F] [Algebra.FiniteType E D]
    (semi : ∀ (g : Gal(F/E)) (t : F), act g (algebraMap F D t) = algebraMap F D (g t)) :
    Algebra.FiniteType E (fixedAlgebra act) := by
  let : Module.Finite (fixedAlgebra act) D := fixedAlgebra_moduleFinite act semi
  exact ⟨fg_of_fg_of_fg E (fixedAlgebra act) D Algebra.FiniteType.out Module.Finite.fg_top
    Subtype.val_injective⟩

/-- After any further base change, the invariant algebra and the
semilinear model give the same coordinates. -/
def fixedAlgebraChangeConstants [IsGalois E F]
    (semi : ∀ (g : Gal(F/E)) (t : F), act g (algebraMap F D t) = algebraMap F D (g t))
    (Ω : Type*) [Field Ω] [Algebra E Ω] [Algebra F Ω] [IsScalarTower E F Ω] :
    (Ω ⊗[E] fixedAlgebra act) ≃ₐ[Ω] Ω ⊗[F] D :=
  (Algebra.TensorProduct.cancelBaseChange E F Ω Ω (fixedAlgebra act)).symm.trans
    (Algebra.TensorProduct.congr (AlgEquiv.refl : Ω ≃ₐ[Ω] Ω)
      (fixedAlgebraBaseChange act semi))

end Descent

section TensorAction
variable {C E F B : Type*} [Field C] [Field E] [Field F] [CommRing B]
  [Algebra E F] [Algebra C F] [Algebra C B]

private theorem symmetric_compatible {T : Type*} [CommRing T] [Algebra C T]
    (c : C ≃+* C) (s : T ≃+* T)
    (h : s.toRingHom.comp (algebraMap C T) = (algebraMap C T).comp c.toRingHom) :
    s.symm.toRingHom.comp (algebraMap C T) = (algebraMap C T).comp c.symm.toRingHom := by
  ext x
  apply s.injective
  have e : s (algebraMap C T (c.symm x)) = algebraMap C T (c (c.symm x)) :=
    DFunLike.congr_fun h (c.symm x)
  simpa using e.symm

private def tensorRingAutomorphism (t : F ≃+* F) (c : C ≃+* C) (s : B ≃+* B)
    (hF : t.toRingHom.comp (algebraMap C F) = (algebraMap C F).comp c.toRingHom)
    (hB : s.toRingHom.comp (algebraMap C B) = (algebraMap C B).comp c.toRingHom) :
    (F ⊗[C] B) ≃+* (F ⊗[C] B) := by
  let f := Algebra.TensorProduct.mapRingHom c.toRingHom t.toRingHom s.toRingHom hF hB
  let g := Algebra.TensorProduct.mapRingHom c.symm.toRingHom t.symm.toRingHom s.symm.toRingHom
      (symmetric_compatible c t hF) (symmetric_compatible c s hB)
  have left : f.comp g = RingHom.id _ := by
    apply RingHom.ext
    intro z
    change f (g z) = z
    induction z using TensorProduct.inductionOn with
    | tmul x y => simp [f, g]
    | add x y hx hy => simpa only [map_add] using congrArg₂ (· + ·) hx hy
  have right : g.comp f = RingHom.id _ := by
    apply RingHom.ext
    intro z
    change g (f z) = z
    induction z using TensorProduct.inductionOn with
    | tmul x y => simp [f, g]
    | add x y hx hy => simpa only [map_add] using congrArg₂ (· + ·) hx hy
  exact RingEquiv.ofRingHom f g left right

private theorem tensorRingAutomorphism_tmul (t : F ≃+* F) (c : C ≃+* C) (s : B ≃+* B)
    (hF : t.toRingHom.comp (algebraMap C F) = (algebraMap C F).comp c.toRingHom)
    (hB : s.toRingHom.comp (algebraMap C B) = (algebraMap C B).comp c.toRingHom)
    (x : F) (y : B) :
    tensorRingAutomorphism t c s hF hB (x ⊗ₜ[C] y) = t x ⊗ₜ[C] s y :=
  Algebra.TensorProduct.mapRingHom_tmul c.toRingHom t.toRingHom s.toRingHom hF hB x y

/-- Combine the field automorphism on the extended constants and the
cover automorphism over their compatible action on the full constants. -/
def tensorAutomorphism (t : Gal(F/E)) (c : C ≃+* C) (s : B ≃+* B)
    (hF : t.toRingHom.comp (algebraMap C F) = (algebraMap C F).comp c.toRingHom)
    (hB : s.toRingHom.comp (algebraMap C B) = (algebraMap C B).comp c.toRingHom) :
    (F ⊗[C] B) ≃ₐ[E] (F ⊗[C] B) :=
  AlgEquiv.ofRingEquiv (f := tensorRingAutomorphism t.toRingEquiv c s hF hB)
    (fun x => by
      rw [Algebra.TensorProduct.algebraMap_apply, tensorRingAutomorphism_tmul]
      change t (algebraMap E F x) ⊗ₜ[C] s 1 = _
      rw [AlgEquiv.commutes, map_one])

@[simp] theorem tensorAutomorphism_tmul (t : Gal(F/E)) (c : C ≃+* C) (s : B ≃+* B)
    (hF : t.toRingHom.comp (algebraMap C F) = (algebraMap C F).comp c.toRingHom)
    (hB : s.toRingHom.comp (algebraMap C B) = (algebraMap C B).comp c.toRingHom)
    (x : F) (y : B) :
    tensorAutomorphism t c s hF hB (x ⊗ₜ[C] y) = t x ⊗ₜ[C] s y :=
  tensorRingAutomorphism_tmul t.toRingEquiv c s hF hB x y

/-- A compatible automorphism of the constant extension defines a
semilinear Galois action when its order divides the constant degree. -/
theorem exists_tensorDescentAction [Finite F] (t : Gal(F/E)) (c : C ≃+* C) (s : B ≃+* B)
    (hF : t.toRingHom.comp (algebraMap C F) = (algebraMap C F).comp c.toRingHom)
    (hB : s.toRingHom.comp (algebraMap C B) = (algebraMap C B).comp c.toRingHom)
    (gen : ∀ g : Gal(F/E), g ∈ Subgroup.zpowers t) (period : s^orderOf t = 1) :
    ∃ act : Gal(F/E) →* ((F ⊗[C] B) ≃ₐ[E] (F ⊗[C] B)),
      (∀ x : F, ∀ y : B, act t (x ⊗ₜ[C] y) = t x ⊗ₜ[C] s y) ∧
      ∀ (g : Gal(F/E)) (x : F),
        act g (algebraMap F (F ⊗[C] B) x) = algebraMap F (F ⊗[C] B) (g x) := by
  let w := tensorAutomorphism t c s hF hB
  have pow_tmul (n : ℕ) (x : F) (y : B) : (w^n) (x ⊗ₜ[C] y) = (t^n) x ⊗ₜ[C] (s^n) y := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [pow_succ', pow_succ', pow_succ', AlgEquiv.mul_apply, AlgEquiv.mul_apply, ih]
      change w ((t^n) x ⊗ₜ[C] (s^n) y) = t ((t^n) x) ⊗ₜ[C] s ((s^n) y)
      exact tensorAutomorphism_tmul t c s hF hB _ _
  have power : w^orderOf t = 1 := by
    apply AlgEquiv.ext
    intro x
    induction x using TensorProduct.inductionOn with
    | tmul x y => rw [pow_tmul, pow_orderOf_eq_one, period]; rfl
    | add x y hx hy => simpa only [map_add] using congrArg₂ (· + ·) hx hy
  let act := monoidHomOfForallMemZpowers gen (orderOf_dvd_iff_pow_eq_one.mpr power)
  have eval : act t = w := monoidHomOfForallMemZpowers_apply_gen _ _
  refine ⟨act, fun x y => ?_, fun g x => ?_⟩
  · rw [eval]
    exact tensorAutomorphism_tmul t c s hF hB x y
  · obtain ⟨n, rfl⟩ := (Submonoid.mem_powers_iff _ _).mp
      (mem_powers_iff_mem_zpowers.mpr (gen g))
    rw [map_pow, eval, Algebra.TensorProduct.algebraMap_apply, pow_tmul, map_one]
    rfl

end TensorAction

section Evaluate
variable {E F D E' Ω : Type*} [Field E] [Field F] [CommRing D] [Field E'] [Field Ω]
  [Algebra E F] [Algebra F D] [Algebra E D] [IsScalarTower E F D]
  [Algebra E E'] [Algebra E' Ω] [Algebra F Ω] [Algebra E Ω]
  [IsScalarTower E F Ω] [IsScalarTower E E' Ω] [Finite F] [IsGalois E F]
  {act : Gal(F/E) →* (D ≃ₐ[E] D)}
  (semi : ∀ (g : Gal(F/E)) (t : F), act g (algebraMap F D t) = algebraMap F D (g t))

/-- A rational evaluation of the invariant model extends to a geometric
evaluation of the original coordinate algebra. -/
def extendEvaluation (f : fixedAlgebra act →ₐ[E] E') : D →ₐ[F] Ω :=
  (Algebra.TensorProduct.lift (Algebra.ofId F Ω)
    ((IsScalarTower.toAlgHom E E' Ω).comp f) (fun _ _ => .all _ _)).comp
    (fixedAlgebraBaseChange act semi).symm.toAlgHom

theorem extendEvaluation_tmul (f : fixedAlgebra act →ₐ[E] E') (t : F)
    (a : fixedAlgebra act) :
    extendEvaluation (Ω := Ω) semi f (fixedAlgebraBaseChange act semi (t ⊗ₜ[E] a)) =
    algebraMap F Ω t * algebraMap E' Ω (f a) := by
  rw [extendEvaluation, AlgHom.comp_apply, AlgEquiv.coe_toAlgHom,
    AlgEquiv.symm_apply_apply, Algebra.TensorProduct.lift_tmul]
  rfl

theorem extendEvaluation_fixed (f : fixedAlgebra act →ₐ[E] E') (a : fixedAlgebra act) :
    extendEvaluation (Ω := Ω) semi f (a : D) = algebraMap E' Ω (f a) := by
  simpa only [fixedAlgebraBaseChange_tmul, map_one, one_mul] using
    extendEvaluation_tmul (Ω := Ω) semi f 1 a

/-- The residue Frobenius condition survives under a rational evaluation
of the descended algebra. -/
theorem extendEvaluation_frobenius [Finite E'] (f : fixedAlgebra act →ₐ[E] E')
    (τ : Gal(F/E))
    (frob : ∀ t : F, algebraMap F Ω (τ t) = (algebraMap F Ω t)^(Nat.card E'))
    (z : D) :
    extendEvaluation (Ω := Ω) semi f (act τ z) =
    (extendEvaluation (Ω := Ω) semi f z)^(Nat.card E') := by
  let := Fintype.ofFinite E'
  let Fr := FiniteField.frobeniusAlgHom E' Ω
  change extendEvaluation (Ω := Ω) semi f (act τ z) = _
  rw [Nat.card_eq_fintype_card]
  change extendEvaluation semi f (act τ z) = Fr (extendEvaluation semi f z)
  let e := fixedAlgebraBaseChange act semi
  obtain ⟨x, rfl⟩ := e.surjective z
  induction x using TensorProduct.inductionOn with
  | tmul t a =>
    have equivariant : act τ (e (t ⊗ₜ[E] a)) = e (τ t ⊗ₜ[E] a) := by
      simp only [e, fixedAlgebraBaseChange_tmul, map_mul, semi, fixedAlgebra_apply]
    rw [equivariant, extendEvaluation_tmul, extendEvaluation_tmul, map_mul,
      Fr.commutes, frob, Nat.card_eq_fintype_card]
    rfl
  | add x y hx hy => simpa only [map_add] using congrArg₂ (· + ·) hx hy

variable {k B : Type*} [Field k] [CommRing B]
  [Algebra k E'] [Algebra k Ω] [IsScalarTower k E' Ω]
  [Algebra k F] [Algebra k D] [IsScalarTower k F D] [IsScalarTower k F Ω]
  [Algebra k B] [Algebra (Polynomial k) B] [IsScalarTower k (Polynomial k) B]
  [Finite E']
  (j : B →ₐ[k] D) (σ : B ≃ₐ[Polynomial k] B) (τ : Gal(F/E))
  (equivariance : ∀ z : B, act τ (j z) = j (σ z))
  (frob : ∀ t : F, algebraMap F Ω (τ t) = (algebraMap F Ω t)^(Nat.card E'))

/-- A rational point of the descended model determines a Frobenius
twisted geometric point above a rational affine coordinate. -/
def twistedPointOfEvaluation (f : fixedAlgebra act →ₐ[E] E') :
    TwistedPoint k E' Ω B σ := by
  let p : B →ₐ[k] Ω := ((extendEvaluation semi f).restrictScalars k).comp j
  have h (z : B) : p (σ z) = (p z)^(Nat.card E') := by
    change extendEvaluation (Ω := Ω) semi f (j (σ z)) = _
    rw [← equivariance]
    exact extendEvaluation_frobenius semi f τ frob (j z)
  have hx : σ (algebraMap (Polynomial k) B X) = algebraMap (Polynomial k) B X :=
    σ.commutes X
  have hb := (Fpt.Kosters.fixed_by_frobenius (k := E')
    (p (algebraMap (Polynomial k) B X))).mp ((h _).symm.trans (congrArg p hx))
  exact ⟨hb.choose, p, hb.choose_spec.symm, h⟩

/-- Restriction to the cover separates rational evaluations whenever its
coordinates, together with the extended constants, generate the
constant extension. -/
def twistedPointEvaluationEmbedding
    (ext : ∀ (g h : D →ₐ[F] Ω), (∀ z : B, g (j z) = h (j z)) → g = h) :
    (fixedAlgebra act →ₐ[E] E') ↪ TwistedPoint k E' Ω B σ where
  toFun := twistedPointOfEvaluation semi j σ τ equivariance frob
  inj' := by
    intro f₁ f₂ hf
    have agree : extendEvaluation (Ω := Ω) semi f₁ = extendEvaluation (Ω := Ω) semi f₂ :=
      ext _ _ (fun z => congrArg (fun x : TwistedPoint k E' Ω B σ => x.point z) hf)
    apply AlgHom.ext
    intro a
    apply (algebraMap E' Ω).injective
    rw [← extendEvaluation_fixed semi f₁, ← extendEvaluation_fixed semi f₂, agree]

end Evaluate

section TensorEvaluation
variable {k E F C B E' Ω : Type*} [Field k] [Field E] [Field F] [Field C] [CommRing B]
  [Field E'] [Field Ω] [Algebra E F] [Algebra C F] [Algebra C B]
  [Algebra k C] [Algebra k F] [Algebra k B] [IsScalarTower k C F] [IsScalarTower k C B]
  [Algebra (Polynomial k) B] [IsScalarTower k (Polynomial k) B]
  [Algebra k E'] [Algebra E E'] [Algebra E Ω] [Algebra k Ω] [Algebra F Ω] [Algebra E' Ω]
  [IsScalarTower k F Ω] [IsScalarTower k E' Ω] [IsScalarTower E F Ω] [IsScalarTower E E' Ω]
  [Finite F] [Finite E'] [IsGalois E F]

/-- Rational evaluations of the invariant affine tensor model inject
into the geometric points for Frobenius selection. -/
def tensorTwistEvaluationEmbedding
    (act : Gal(F/E) →* ((F ⊗[C] B) ≃ₐ[E] (F ⊗[C] B)))
    (semi : ∀ (g : Gal(F/E)) (t : F),
      act g (algebraMap F (F ⊗[C] B) t) = algebraMap F (F ⊗[C] B) (g t))
    (σ : B ≃ₐ[Polynomial k] B) (τ : Gal(F/E))
    (equivariance : ∀ (t : F) (z : B), act τ (t ⊗ₜ[C] z) = τ t ⊗ₜ[C] σ z)
    (frob : ∀ t : F, algebraMap F Ω (τ t) = (algebraMap F Ω t)^(Nat.card E')) :
    (fixedAlgebra act →ₐ[E] E') ↪ TwistedPoint k E' Ω B σ := by
  let j : B →ₐ[k] (F ⊗[C] B) :=
    (Algebra.TensorProduct.includeRight (R := C) (A := F) (B := B)).restrictScalars k
  have equivariance' (z : B) : act τ (j z) = j (σ z) := by
    change act τ (1 ⊗ₜ[C] z) = 1 ⊗ₜ[C] σ z
    rw [equivariance, map_one]
  refine twistedPointEvaluationEmbedding semi j σ τ equivariance' frob ?_
  intro g h points
  apply AlgHom.ext
  intro x
  induction x using TensorProduct.inductionOn with
  | tmul t z =>
    have ht : t ⊗ₜ[C] z = (algebraMap F (F ⊗[C] B) t) * j z := by
      change t ⊗ₜ[C] z = (t ⊗ₜ[C] (1 : B)) * (1 ⊗ₜ[C] z)
      simp
    rw [ht, map_mul, map_mul, g.commutes, h.commutes, points z]
  | add x y hx hy => simpa only [map_add] using congrArg₂ (· + ·) hx hy

end TensorEvaluation
end
end Fpt.Rosen
