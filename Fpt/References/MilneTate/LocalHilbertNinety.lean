import Fpt.References.MilneLocalEuler.ShapiroGalois
import Mathlib.RepresentationTheory.Homological.GroupCohomology.Hilbert90

/-! Continuous Hilbert 90 for the discrete units of a Galois extension.
A finite Galois stage through which the cocycle factors also contains
all its values. Compare Nyll's additive finite-stage argument in
`GaloisCohomology.FieldTheory.ContinuousAdditiveHilbert90`. -/
namespace Fpt.MilneTate
open scoped Topology
noncomputable section

variable {K L : Type*} [Field K] [Field L] [Algebra K L] [IsGalois K L]

theorem continuous_hilbert90 (c : Gal(L/K) → Lˣ)
    (hc : ∀ g h : Gal(L/K), (c (g*h):L) = g (c h : L) * (c g : L))
    (ho : IsOpen {g : Gal(L/K) | c g = 1}) :
    ∃ b : Lˣ, ∀ g : Gal(L/K), g (b:L) / (b:L) = (c g:L) := by
  have one : c 1 = 1 := by
    apply Units.ext
    have h : (c 1 : L) = c 1 * c 1 := hc 1 1
    exact (mul_left_cancel₀ (c 1).ne_zero ((mul_one _).trans h)).symm
  obtain ⟨E,hE⟩ := (InfiniteGalois.krullTopology_mem_nhds_one_iff_of_isGalois _).mp (ho.mem_nhds one)
  let res : Gal(L/K) →* Gal(E/K) := AlgEquiv.restrictNormalHom E
  have onto : Function.Surjective res := AlgEquiv.restrictNormalHom_surjective L
  have kernel (g : Gal(L/K)) (hg : res g = 1) : c g = 1 := by
    apply hE
    change g ∈ E.toIntermediateField.fixingSubgroup
    rw [← IntermediateField.restrictNormalHom_ker]
    exact hg
  have factors (g h : Gal(L/K)) (he : res g = res h) : c g = c h := by
    have h₀ : res (h⁻¹*g) = 1 := by rw [map_mul,map_inv,he,inv_mul_cancel]
    have e := hc h (h⁻¹*g)
    rw [mul_inv_cancel_left,kernel _ h₀,Units.val_one,map_one,one_mul] at e
    exact Units.ext e
  have inside (g : Gal(L/K)) : (c g:L) ∈ E.toIntermediateField := by
    rw [← InfiniteGalois.fixedField_fixingSubgroup E.toIntermediateField, IntermediateField.mem_fixedField_iff]
    intro h hh
    have hres : res h = 1 := by
      change h ∈ (AlgEquiv.restrictNormalHom E).ker
      rw [IntermediateField.restrictNormalHom_ker]
      exact hh
    have equal := factors (h*g) g (by rw [map_mul,hres,one_mul])
    simpa only [equal,kernel h hres,Units.val_one,mul_one] using (hc h g).symm
  let cE (g : Gal(E/K)) : Eˣ := Units.mk0
    (⟨c (onto g).choose,inside _⟩ : E) (fun z => (c _).ne_zero (congrArg Subtype.val z))
  have lift (g : Gal(L/K)) : ((cE (res g)).val : L) = c g :=
    congrArg Units.val (factors (onto (res g)).choose g (onto (res g)).choose_spec)
  have coc : groupCohomology.IsMulCocycle₁ cE := by
    rintro g h
    obtain ⟨g,rfl⟩ := onto g
    obtain ⟨h,rfl⟩ := onto h
    apply Units.ext
    apply Subtype.ext
    change ((cE (res g * res h)).val : L) = ((res g (cE (res h)).val : E) : L) * ((cE (res g)).val : L)
    rw [← map_mul,lift]
    calc
      _ = g (c h : L) * (c g : L) := hc g h
      _ = g ((cE (res h)).val : L) * ((cE (res g)).val : L) := by rw [lift,lift]
      _ = _ := congrArg (· * ((cE (res g)).val : L))
        (g.restrictNormal_commutes E (cE (res h)).val).symm
  obtain ⟨b,hb⟩ := groupCohomology.isMulCoboundary₁_of_isMulCocycle₁_of_aut_to_units cE coc
  refine ⟨Units.map E.val.toMonoidHom b,fun g => ?_⟩
  have eb := congrArg (fun u : Eˣ => (u.val:L)) (hb (res g))
  simp only [Units.val_div_eq_div_val,IntermediateField.coe_div] at eb
  change ((res g b.val : E) : L) / (b.val:L) = ((cE (res g)).val : L) at eb
  exact (congrArg (· / (b.val:L)) (g.restrictNormal_commutes E b.val).symm).trans (eb.trans (lift g))

end
end Fpt.MilneTate
