import Fpt.References.MilneConstant.MixedSourceQuasiSection
import Mathlib.Tactic

/-! Passing from actual morphisms to their rational span in the trace argument. -/
namespace Fpt.MilneConstant.TateGraph
noncomputable section
variable {V K : Type*} [AddCommGroup V] [Module ℚ V] [Field K] [CharZero K]

/-- Every row in the rational span of an additive subgroup becomes an
actual row after multiplication by a positive denominator. -/
theorem exists_denominator_in_rows (A : AddSubgroup V) {v : V}
    (hv : v ∈ Submodule.span ℚ (A : Set V)) : ∃ d : ℕ, 0 < d ∧ d • v ∈ A := by
  induction hv using Submodule.span_induction with
  | mem x hx => exact ⟨1,by decide,by simpa using hx⟩
  | zero => exact ⟨1,by decide,by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨b,hb,xb⟩ := hx
    obtain ⟨c,hc,yc⟩ := hy
    refine ⟨b*c,Nat.mul_pos hb hc,?_⟩
    rw [smul_add, Nat.mul_comm b c, mul_smul, Nat.mul_comm c b, mul_smul]
    exact A.add_mem (A.nsmul_mem xb _) (A.nsmul_mem yc _)
  | smul a x _ hx =>
    obtain ⟨b,hb,xb⟩ := hx
    refine ⟨a.den*b,Nat.mul_pos a.den_pos hb,?_⟩
    have h : (a.den : ℚ) * a = a.num := by
      conv_lhs => rhs; rw [← a.num_div_den]
      field_simp
    have eq : (a.den*b) • (a • x) = a.num • (b • x) := by
      rw [← Nat.cast_smul_eq_nsmul ℚ, ← Int.cast_smul_eq_zsmul ℚ,
        ← Nat.cast_smul_eq_nsmul ℚ b, smul_smul, smul_smul, Nat.cast_mul, ← h]
      ring_nf
    exact eq ▸ A.zsmul_mem xb _

/-- A test taking rational values on actual maps is a rational linear
functional on their entire rational span. -/
theorem lift_rational_test (A : AddSubgroup V) (t : V →ₗ[ℚ] K)
    (ground : ∀ v ∈ A, ∃ c : ℚ, algebraMap ℚ K c = t v) :
    ∃ tr : (Submodule.span ℚ (A : Set V)) →ₗ[ℚ] ℚ,
      ∀ v, algebraMap ℚ K (tr v) = t v := by
  let e := Algebra.linearMap ℚ K
  let h (v : Submodule.span ℚ (A : Set V)) : t v ∈ LinearMap.range e := by
    rcases v with ⟨v,hv⟩
    change t v ∈ LinearMap.range e
    induction hv using Submodule.span_induction with
    | mem x hx => exact ground x hx
    | zero => simp
    | add x y _ _ hx hy => simpa only [map_add] using (LinearMap.range e).add_mem hx hy
    | smul q x _ hx => simpa only [map_smul] using (LinearMap.range e).smul_mem q hx
  let g := LinearEquiv.ofInjective e (algebraMap ℚ K).injective
  let tr := g.symm.toLinearMap.comp ((t.comp (Submodule.span ℚ (A : Set V)).subtype).codRestrict _ h)
  refine ⟨tr, fun v => ?_⟩
  exact congrArg Subtype.val (g.apply_symm_apply ⟨t v,h v⟩)

section Recovery
variable {E Z J H ι : Type*}
  [AddCommGroup E] [Module K E] [Module.Finite K E] [Nontrivial E]
  [AddCommGroup Z] [Module K Z] [AddCommGroup J] [Module K J]
  [AddCommGroup H] [Module K H]
  [Module ℚ (Z →ₗ[K] E)] [IsScalarTower ℚ K (Z →ₗ[K] E)]

/-- In the elliptic application the quasi-section and trace assertions
need only be proved on individual ground-field homomorphisms. -/
theorem mixed_graph_of_actual_quasi_sections
    (A : AddSubgroup (Z →ₗ[K] E)) (C : Subalgebra K (Module.End K E))
    (h : H →ₗ[K] (E →ₗ[K] Z)) (cols : ι → H)
    (rational : ∀ i (v : Z →ₗ[K] E), v ∈ A → ∃ c : ℚ,
      algebraMap ℚ K c = LinearMap.trace K E (v.comp (h (cols i))))
    (section_of_ne : ∀ (v : Z →ₗ[K] E), v ∈ A → v ≠ 0 → ∃ (i : ι) (c : K), c ≠ 0 ∧
      v.comp (h (cols i)) = c • LinearMap.id)
    (f : Z →ₗ[K] E) (q : Z →ₗ[K] J) (u : E →ₗ[K] J)
    (onto : Function.Surjective f) (graph : ∀ z, q z = u (f z))
    (closed : ∀ a : C, a.val.comp f ∈ Submodule.span K (A : Set (Z →ₗ[K] E)))
    (hf : ∀ x, f.comp (h x) ∈ C) :
    ∃ x : H, f.comp (h x) = LinearMap.id ∧ u = q.comp (h x) := by
  let U := Submodule.span ℚ (A : Set (Z →ₗ[K] E))
  let test (i : ι) := (LinearMap.trace K E).comp
    ((LinearMap.llcomp K E Z E).flip (h (cols i)))
  choose tr htr using fun i => lift_rational_test A ((test i).restrictScalars ℚ) (rational i)
  apply mixed_graph_of_ground_quasi_sections C h U cols tr (fun i v => (htr i v).symm)
    _ f q u onto graph _ hf
  · intro v hv
    obtain ⟨d,hd,actual⟩ := exists_denominator_in_rows A v.property
    have nz : (v : Z →ₗ[K] E) ≠ 0 := fun eq => hv (Subtype.ext eq)
    have hdK : (d : K) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
    have hn : d • v.val ≠ 0 := by
      rw [← Nat.cast_smul_eq_nsmul K]
      exact smul_ne_zero hdK nz
    obtain ⟨i,c,hc,hi⟩ := section_of_ne _ actual hn
    refine ⟨i,(d : K)⁻¹*c,mul_ne_zero (inv_ne_zero hdK) hc,?_⟩
    rw [← Nat.cast_smul_eq_nsmul K, LinearMap.smul_comp] at hi
    rw [← smul_smul, ← hi, inv_smul_smul₀ hdK]
  · intro a
    apply Submodule.span_mono _ (closed a)
    exact Submodule.subset_span
end Recovery

end
end Fpt.MilneConstant.TateGraph
