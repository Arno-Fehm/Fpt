import Fpt.References.MilneTate.LocalHilbertFactor
import Fpt.References.MilneTate.LocalHilbertNinety

/-! A quadratic cyclic factor set is a coboundary only when its parameter
is a norm. Restriction to the kernel and Hilbert 90 first normalize the
trivializing cochain, leaving only its value at the nonidentity coset. -/
namespace Fpt.MilneTate
open Fpt.MilneLocalEuler
noncomputable section

private theorem value_of_normalized_factor {G V : Type*} [Group G] [CommGroup V]
    [MulDistribMulAction G V] (χ : G →* SignGroup) (B : V) (f : G → V)
    (htriv : ∀ g, χ g = 1 → f g = 1)
    (hf : ∀ g h, f g * (g • f h) = f (g*h) * (if χ g ≠ 1 ∧ χ h ≠ 1 then B else 1)) :
    ∃ r : V, ∀ g : G, g • r = if χ g = 1 then r else B/r := by
  by_cases trivial : ∀ g, χ g = 1
  · exact ⟨1,fun g => by simp [trivial]⟩
  push_neg at trivial
  obtain ⟨j,hj⟩ := trivial
  have cosets (g h : G) (he : χ g = χ h) : f g = f h := by
    have hk : χ (g⁻¹*h) = 1 := by rw [map_mul,map_inv,he,inv_mul_cancel]
    have eq := hf g (g⁻¹*h)
    simpa [hk,htriv _ hk] using eq
  refine ⟨f j,fun g => ?_⟩
  have e := hf g j
  by_cases h : χ g = 1
  · have hh : χ (g*j) = χ j := by rw [map_mul,h,one_mul]
    simpa [h,htriv _ h,cosets _ _ hh] using e
  · have eq : χ g = χ j := by
      rcases sign_cases (χ g) with h₀ | h₁ <;> rcases sign_cases (χ j) with j₀ | j₁ <;> simp_all
    have sq : χ j * χ j = 1 := by
      rcases sign_cases (χ j) with hh | hh <;> rw [hh] <;> decide
    have hh : χ (g*j) = 1 := by rw [map_mul,eq,sq]
    rw [if_neg h]
    have ep : (g • f j) * f j = B := by
      simpa [h,hj,htriv _ hh,cosets _ _ eq,mul_comm] using e
    calc
      _ = ((g • f j)*f j)/f j := by simp
      _ = B/f j := congrArg (· / f j) ep

variable {K L : Type*} [Field K] [Field L] [Algebra K L] [IsGalois K L]

theorem radical_norm_witness (χ : Gal(L/K) →ₜ* SignGroup) (B : Lˣ) (d : Gal(L/K) → Lˣ)
    (ho : IsOpen {g : Gal(L/K) | d g = 1})
    (hd : ∀ g h, d g * (g • d h) = d (g*h) * (if χ g ≠ 1 ∧ χ h ≠ 1 then B else 1)) :
    ∃ r : Lˣ, ∀ g : Gal(L/K), g • r = if χ g = 1 then r else B/r := by
  let H := χ.toMonoidHom.ker
  have hH : IsOpen (H : Set Gal(L/K)) := (isOpen_discrete ({1} : Set SignGroup)).preimage χ.continuous
  let E := IntermediateField.fixedField H
  let e := Shapiro.openSubgroupGaloisEquiv H hH
  have act (h : H) (t : L) : (e h) t = h.val t := Shapiro.openSubgroupGaloisEquiv_apply H hH h t
  let c (τ : Gal(L/E)) := d (e.symm τ).val
  have param (h j : H) : d h.val * (h.val • d j.val) = d (h*j).val := by
    simpa [show χ h.val = 1 from h.property] using hd h.val j.val
  have coc (τ σ : Gal(L/E)) : (c (τ*σ) : L) = τ (c σ:L) * (c τ:L) := by
    obtain ⟨h,rfl⟩ := e.surjective τ
    obtain ⟨j,rfl⟩ := e.surjective σ
    simp only [c,← map_mul,e.symm_apply_apply,act]
    exact (congrArg Units.val (param h j)).symm.trans (mul_comm _ _)
  have op : IsOpen {τ : Gal(L/E) | c τ = 1} := ho.preimage (continuous_subtype_val.comp e.symm.continuous)
  obtain ⟨t,ht⟩ := continuous_hilbert90 c coc op
  let f (g : Gal(L/K)) := d g * t / (g • t)
  apply value_of_normalized_factor χ.toMonoidHom B f
  · intro g hg
    let h : H := ⟨g,hg⟩
    have eq := ht (e h)
    change (e h) (t:L) / (t:L) = (d (e.symm (e h)).val : L) at eq
    rw [act,e.symm_apply_apply] at eq
    apply div_eq_one.mpr
    apply Units.ext
    exact (div_eq_iff (Units.ne_zero _)).mp eq |>.symm
  · intro g h
    dsimp only [f]
    rw [smul_div',smul_mul',← mul_smul]
    calc
      _ = (d g * (g • d h)) * t / ((g*h) • t) := by
        simp only [div_eq_mul_inv]
        calc
          _ = ((g • t)⁻¹ * (g • t)) * (d g * (g • d h) * t * ((g*h) • t)⁻¹) := by ac_rfl
          _ = _ := by simp
      _ = _ := by rw [hd]; simp only [div_eq_mul_inv]; ac_rfl

end
end Fpt.MilneTate
