import Fpt.References.MilneConstant.JacobianTate

/-! The prime-to-characteristic part of the Jacobian extension-group
calculation. The geometric inputs are the finite-level exact sequences
for `Ext¹(J,E)[2^n]` and the Tate homomorphism theorem. This file proves
the inverse-limit argument, including the existence of compatible lifts.

The finite-field Tate theorem is used only in its integral spanning form:
the equivariant maps on Tate modules belong to the `ℤ₂`-span of the maps
induced by algebraic homomorphisms `J → E`. -/

namespace Fpt.MilneConstant.JacobianTate
open AddCommGroup
noncomputable section

variable {J E A : Type*} [AddCommGroup J] [AddCommGroup E] [AddCommGroup A]

/-- Every element of the integral span of geometric homomorphisms can be
approximated, at any fixed torsion level, by one geometric homomorphism.
The approximating integer scalars are the residues of the 2-adic scalars. -/
theorem approximate_of_mem_span (algebraic : AddSubgroup (J →+ E))
    (u : tateModule 2 J →ₗ[ℤ_[2]] tateModule 2 E)
    (hu : u ∈ Submodule.span ℤ_[2] (tateModule.map (ℓ := 2) '' (algebraic : Set (J →+ E))))
    (n : ℕ) : ∃ g ∈ algebraic, ∀ t : tateModule 2 J, (u t).1 n = g (t.1 n) := by
  induction hu using Submodule.span_induction with
  | mem u hu =>
      obtain ⟨g,hg,rfl⟩ := hu
      exact ⟨g,hg,fun _ => rfl⟩
  | zero => exact ⟨0,algebraic.zero_mem,fun _ => rfl⟩
  | add u v _ _ hu hv =>
      obtain ⟨g,hg,eg⟩ := hu
      obtain ⟨h,hh,eh⟩ := hv
      exact ⟨g+h,algebraic.add_mem hg hh,fun t => congrArg₂ (·+·) (eg t) (eh t)⟩
  | smul c u _ hu =>
      obtain ⟨g,hg,eg⟩ := hu
      refine ⟨(c.appr n : ℤ) • g,algebraic.zsmul_mem hg _,fun t => ?_⟩
      change (c • u t : tateModule 2 E).1 n = (c.appr n : ℤ) • g (t.1 n)
      rw [tateModule.coe_smul_apply, eg t]

variable {j : J →+ J} {e : E →+ E}

private theorem restrict_obstruction (δ : ∀ n : ℕ, equivariantHom j e n →+ A)
    (next : ∀ (n : ℕ) (g : equivariantHom j e (n+1)),
      δ n (restrict j e (Nat.le_succ n) g) = (2 : ℤ) • δ (n+1) g)
    {m n : ℕ} (h : m ≤ n) (g : equivariantHom j e n) :
    δ m (restrict j e h g) = (2 : ℤ)^(n-m) • δ n g := by
  induction n,h using Nat.le_induction with
  | base => simp only [Nat.sub_self,pow_zero,one_smul]; rfl
  | succ n h ih =>
      change δ m (restrict j e h (restrict j e (Nat.le_succ n) g)) = _
      rw [ih, next, smul_smul, ← pow_succ, Nat.succ_sub h]

private theorem compatible_lifts
    [∀ n : ℕ, Finite (torsion J n)] [∀ n : ℕ, Finite (torsion E n)]
    (δ : ∀ n : ℕ, equivariantHom j e n →+ A)
    (cover : ∀ (n : ℕ) (x : torsion A n), ∃ g, δ n g = x.1)
    (next : ∀ (n : ℕ) (g : equivariantHom j e (n+1)),
      δ n (restrict j e (Nat.le_succ n) g) = (2 : ℤ) • δ (n+1) g)
    (t : tateModule 2 A) :
    ∃ f : ∀ n : ℕ, equivariantHom j e n, Compatible f ∧ ∀ n, δ n (f n) = t.1 n := by
  let fiber (n : ℕ) := {g : equivariantHom j e n // δ n g = t.1 n}
  have (n : ℕ) : Finite (fiber n) := inferInstanceAs (Finite {g : equivariantHom j e n // _})
  have (n : ℕ) : Nonempty (fiber n) := by
    obtain ⟨g,hg⟩ := cover n (tateModule.toTorsionBy 2 A n t)
    exact ⟨g,hg⟩
  let proj {m n : ℕ} (h : m ≤ n) (g : fiber n) : fiber m :=
    ⟨restrict j e h g.1, by
      rw [restrict_obstruction δ next, g.2]
      simpa only [Nat.add_sub_of_le h, Nat.cast_ofNat] using tateModule.pow_zsmul_coe_add t m (n-m)⟩
  obtain ⟨f,hf⟩ := exists_seq_forall_proj_of_forall_finite (α := fiber)
    (fun h => proj h) (fun {_} _ => rfl) (fun {_ _ _} _ _ _ => rfl)
    (fun _ _ => Set.toFinite _)
  exact ⟨fun n => (f n).1,fun h => congrArg Subtype.val (hf h),fun n => (f n).2⟩

/-- The rational Tate theorem suffices: for each equivariant integral map
one may clear a power of two depending on that map. The two-adic Tate
module of the obstruction group has no two-power torsion. -/
theorem subsingleton_of_tate_span_up_to_power
    [∀ n : ℕ, Finite (torsion J n)] [∀ n : ℕ, Finite (torsion E n)]
    (divide : ∀ x : J, ∃ y : J, (2 : ℤ) • y = x)
    (algebraic : AddSubgroup (J →+ E))
    (span : ∀ u : tateModule 2 J →ₗ[ℤ_[2]] tateModule 2 E,
      (∀ t, u (tateModule.map j t) = tateModule.map e (u t)) →
      ∃ r : ℕ, (2 : ℤ)^r • u ∈
        Submodule.span ℤ_[2] (tateModule.map (ℓ := 2) '' (algebraic : Set (J →+ E))))
    (δ : ∀ n : ℕ, equivariantHom j e n →+ A)
    (cover : ∀ (n : ℕ) (x : torsion A n), ∃ g, δ n g = x.1)
    (next : ∀ (n : ℕ) (g : equivariantHom j e (n+1)),
      δ n (restrict j e (Nat.le_succ n) g) = (2 : ℤ) • δ (n+1) g)
    (zero : ∀ (n : ℕ) (g : equivariantHom j e n) (h : J →+ E), h ∈ algebraic →
      (∀ x : torsion J n, g.1 x = h x.1) → δ n g = 0) : Subsingleton (tateModule 2 A) := by
  apply (subsingleton_iff_forall_eq 0).mpr
  intro t
  obtain ⟨f,hf,ft⟩ := compatible_lifts δ cover next t
  obtain ⟨r,sp⟩ := span (linearMap f hf) (linearMap_commutes f hf)
  apply tateModule.eq_zero_of_pow_zsmul_eq_zero (k := r)
  apply Subtype.ext
  funext n
  obtain ⟨h,hh,agree⟩ := approximate_of_mem_span algebraic _ sp n
  change (2 : ℤ)^r • t.1 n = 0
  rw [← ft n, ← map_zsmul]
  apply zero n _ h hh
  intro x
  obtain ⟨s,rfl⟩ := tateModule.surjective_toTorsionBy divide n x
  exact agree s

/-- In the integral form of the Tate theorem, denominators are unnecessary. -/
theorem subsingleton_of_tate_span
    [∀ n : ℕ, Finite (torsion J n)] [∀ n : ℕ, Finite (torsion E n)]
    (divide : ∀ x : J, ∃ y : J, (2 : ℤ) • y = x)
    (algebraic : AddSubgroup (J →+ E))
    (span : ∀ u : tateModule 2 J →ₗ[ℤ_[2]] tateModule 2 E,
      (∀ t, u (tateModule.map j t) = tateModule.map e (u t)) →
      u ∈ Submodule.span ℤ_[2] (tateModule.map (ℓ := 2) '' (algebraic : Set (J →+ E))))
    (δ : ∀ n : ℕ, equivariantHom j e n →+ A)
    (cover : ∀ (n : ℕ) (x : torsion A n), ∃ g, δ n g = x.1)
    (next : ∀ (n : ℕ) (g : equivariantHom j e (n+1)),
      δ n (restrict j e (Nat.le_succ n) g) = (2 : ℤ) • δ (n+1) g)
    (zero : ∀ (n : ℕ) (g : equivariantHom j e n) (h : J →+ E), h ∈ algebraic →
      (∀ x : torsion J n, g.1 x = h x.1) → δ n g = 0) : Subsingleton (tateModule 2 A) :=
  subsingleton_of_tate_span_up_to_power divide algebraic
    (fun u hu => ⟨0,by simpa using span u hu⟩) δ cover next zero

end
end Fpt.MilneConstant.JacobianTate
