import Fpt.References.MilneLocalEuler.Shapiro

/-! At an element acting trivially on the permutation set, inverse Shapiro
can be read off from the orbit characters on conjugates of that element. -/
namespace Fpt.MilneCasselsTate
open Fpt.Kummer Fpt.MilneLocalEuler.Shapiro MulAction
noncomputable section

variable {G X : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [MulAction G X]
  [TopologicalSpace X] [DiscreteTopology X] [ContinuousSMul G X]

private theorem cast_character_apply {A B : Subgroup G} (e : A = B)
    (χ : Character A) (g : B) :
    (Eq.rec (motive := fun (H : Subgroup G) _ => Character ↥A ≃+ Character ↥H)
      (AddEquiv.refl (Character A)) e χ).toMul g =
      χ.toMul ⟨g.val, e.symm ▸ g.property⟩ := by
  subst B
  rfl

private theorem orbit_character_apply (c : cocycles G (Functions X))
    (o : orbitRel.Quotient G X) (g : stabilizer G o.out) :
    (orbitEquiv G X (QuotientAddGroup.mk' _ c) o).toMul g =
      Multiplicative.ofAdd (c.val g.val o.out) := by
  unfold orbitEquiv componentEquiv
  simp only [AddEquiv.trans_apply, AddEquiv.piCongrRight_apply, cast_character_apply,
    transitiveEquiv_apply]
  rfl

private theorem cocycle_conjugate_apply (c : cocycles G (Functions X)) (i σ : G)
    (fixes : ∀ x : X, i • x = x) (x : X) :
    c.val (σ⁻¹ * i * σ) x = c.val i (σ • x) := by
  have hfix (y : X) : i⁻¹ • y = y := by
    exact (congrArg (i⁻¹ • ·) (fixes y)).symm.trans (inv_smul_smul i y)
  have he : c.val (σ⁻¹ * i * σ) =
      c.val (σ⁻¹ * σ) + σ⁻¹ • c.val i := by
    rw [c.property.2, c.property.2 σ⁻¹ i, c.property.2 σ⁻¹ σ, mul_smul]
    have hi : i • c.val σ = c.val σ := funext (fun y => by rw [smul_apply, hfix])
    rw [hi, add_right_comm]
  rw [he, inv_mul_cancel, cocycle_at_one, zero_add, smul_apply, inv_inv]

/-- Inertia vanishes on the inverse Shapiro cocycle if the orbit
characters kill the conjugates of that inertia element. -/
theorem permutation_cocycle_zero_of_orbit_characters
    (c : cocycles G (Functions X)) (i : G)
    (fixes : ∀ x : X, i • x = x)
    (h : ∀ (o : orbitRel.Quotient G X) (σ : G),
      (orbitEquiv G X (QuotientAddGroup.mk' _ c) o).toMul
        ⟨σ⁻¹ * i * σ, by
          change (σ⁻¹ * i * σ) • o.out = o.out
          rw [mul_smul, mul_smul, fixes, inv_smul_smul]⟩ = 1) :
    c.val i = 0 := by
  funext x
  let o : orbitRel.Quotient G X := Quotient.mk'' x
  have hx : x ∈ orbit G o.out := MulAction.mem_orbit_iff.mpr (Quotient.exact o.out_eq'.symm)
  obtain ⟨σ, hσ⟩ := hx
  change σ • o.out = x at hσ
  have e := h o σ
  rw [orbit_character_apply, cocycle_conjugate_apply c i σ fixes, hσ] at e
  exact e

end
end Fpt.MilneCasselsTate
