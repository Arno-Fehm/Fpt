import Mathlib.AlgebraicGeometry.ResidueField
import Mathlib.FieldTheory.Finite.Basic

/-! Points whose image belongs to a fixed finite subset of a scheme contribute
a bounded error to point counts over finite extensions of a finite field. -/

namespace Fpt.Rosen

open AlgebraicGeometry CategoryTheory

private theorem finite_ringHom_of_finite {D Ω : Type*} [Field D] [Finite D] [Field Ω] :
    Finite (D →+* Ω) := by
  classical
  let : Fintype D := Fintype.ofFinite D
  let p : Polynomial Ω := Polynomial.X ^ Fintype.card D - Polynomial.X
  have hp : p ≠ 0 := FiniteField.X_pow_card_sub_X_ne_zero Ω Fintype.one_lt_card
  let j (f : D →+* Ω) (x : D) : {z // z ∈ p.roots.toFinset} :=
    ⟨f x, by
      have h : f x ^ Fintype.card D = f x := by
        rw [← map_pow, FiniteField.pow_card]
      rw [Multiset.mem_toFinset, Polynomial.mem_roots hp]
      simp [p, Polynomial.IsRoot, h]⟩
  exact Finite.of_injective j (fun f g h => RingHom.ext fun x =>
    congrArg Subtype.val (congrFun h x))

universe u

/-- Viewed in one common field, points supported on a finite subset are
uniformly bounded over all finite coefficient fields. -/
theorem card_fieldMorphisms_over_finite_set (X : Scheme.{u}) {s : Set X}
    (hs : s.Finite) (Ω : Type u) [Field Ω] :
    ∃ B : ℕ, ∀ (E : Type u) [Field E] [Finite E], (E →+* Ω) →
      Finite {g : Spec (CommRingCat.of E) ⟶ X // g default ∈ s} ∧
        Nat.card {g : Spec (CommRingCat.of E) ⟶ X // g default ∈ s} ≤ B := by
  classical
  let : Finite s := hs.to_subtype
  let R (x : s) := {f : X.residueField (x : X) →+* Ω // Finite (X.residueField (x : X))}
  let : ∀ x : s, Finite (R x) := fun x => by
    by_cases h : Finite (X.residueField (x : X))
    · let : Finite (X.residueField (x : X) →+* Ω) := finite_ringHom_of_finite
      exact Finite.of_injective Subtype.val Subtype.val_injective
    · have : IsEmpty (R x) := ⟨fun f => h f.property⟩
      infer_instance
  refine ⟨Nat.card (Σ x : s, R x), fun E _ _ j => ?_⟩
  let e := Scheme.SpecToEquivOfField E X
  let S := Σ x : s, X.residueField (x : X) ⟶ CommRingCat.of E
  let restrict (p : {g : Spec (CommRingCat.of E) ⟶ X // g default ∈ s}) : S :=
    ⟨⟨(e p.val).1, by
      let x : Spec (CommRingCat.of E) := IsLocalRing.closedPoint E
      have h : x = default := Subsingleton.elim _ _
      change p.val x ∈ s
      exact h.symm ▸ p.property⟩, (e p.val).2⟩
  let forget (a : S) : Σ x : X, X.residueField x ⟶ CommRingCat.of E := ⟨a.1.val, a.2⟩
  have hrestrict : Function.Injective restrict := by
    intro p q hpq
    apply Subtype.ext
    apply e.injective
    change forget (restrict p) = forget (restrict q)
    exact congrArg forget hpq
  let lift (p : S) : Σ x : s, R x :=
    ⟨p.1, j.comp p.2.hom, Finite.of_injective _ p.2.hom.injective⟩
  have hlift : Function.Injective lift := by
    rintro ⟨x, φ⟩ ⟨y, ψ⟩ hpq
    have hxy : x = y := congrArg Sigma.fst hpq
    subst y
    have hmaps := eq_of_heq (Sigma.mk.inj hpq).2
    refine congrArg (Sigma.mk x) (CommRingCat.hom_ext (RingHom.ext fun z => ?_))
    exact j.injective (congrArg (fun f : R x => f.val z) hmaps)
  exact ⟨Finite.of_injective _ (hlift.comp hrestrict),
    Nat.card_le_card_of_injective _ (hlift.comp hrestrict)⟩

/-- `E`-valued points of a scheme over `k`. -/
abbrev RationalPoint {k : Type u} [Field k] {X : Scheme.{u}}
    (p : X ⟶ Spec (CommRingCat.of k)) (E : Type u) [Field E] [Algebra k E] :=
  {g : Spec (CommRingCat.of E) ⟶ X //
    g ≫ p = Spec.map (CommRingCat.ofHom (algebraMap k E))}

variable {k : Type u} [Field k] {U X : Scheme.{u}}
  (p : X ⟶ Spec (CommRingCat.of k)) (i : U ⟶ X) [IsOpenImmersion i]
  (E : Type u) [Field E] [Algebra k E]

/-- Points of an open subscheme are exactly the ambient points whose support
belongs to the image of the open immersion. -/
noncomputable def rationalPointOpenEquiv :
    RationalPoint (i ≫ p) E ≃
      {g : RationalPoint p E // g.val default ∈ Set.range i.base} where
  toFun g := ⟨⟨g.val ≫ i, by rw [Category.assoc]; exact g.property⟩,
    ⟨g.val default, rfl⟩⟩
  invFun g := by
    let h : Set.range g.val.val.base ⊆ Set.range i.base := fun _ ⟨y, hy⟩ => by
      rw [← hy, Unique.eq_default y]
      exact g.property
    let lift := IsOpenImmersion.lift i g.val.val h
    have fac : lift ≫ i = g.val.val := IsOpenImmersion.lift_fac i g.val.val h
    exact ⟨lift, ((Category.assoc lift i p).symm.trans
      (congrArg (fun g : Spec (CommRingCat.of E) ⟶ X => g ≫ p) fac)).trans g.val.property⟩
  left_inv g := Subtype.ext ((cancel_mono i).mp (IsOpenImmersion.lift_fac _ _ _))
  right_inv g := by
    refine Subtype.ext (Subtype.ext ?_)
    exact IsOpenImmersion.lift_fac i g.val.val _

/-- A compactification with finite boundary adds a uniformly bounded number
of points over all finite extensions embedded in a fixed field. -/
theorem card_rationalPoint_le_add_boundary (hs : (Set.range i.base)ᶜ.Finite)
    (Ω : Type u) [Field Ω] :
    ∃ B : ℕ, ∀ (E : Type u) [Field E] [Finite E] [Algebra k E], (E →+* Ω) →
      Nat.card (RationalPoint p E) ≤ Nat.card (RationalPoint (i ≫ p) E) + B := by
  classical
  obtain ⟨B, hB⟩ := card_fieldMorphisms_over_finite_set X hs Ω
  refine ⟨B, fun E _ _ _ j => ?_⟩
  by_cases hfin : Finite (RationalPoint p E)
  · let s : Set (RationalPoint p E) :=
      {g | g.val default ∈ Set.range i.base}
    let forget (g : (sᶜ : Set (RationalPoint p E))) :
        {g : Spec (CommRingCat.of E) ⟶ X // g default ∈ (Set.range i.base)ᶜ} :=
      ⟨g.val.val, g.property⟩
    have inj : Function.Injective forget := by
      intro a b h
      apply Subtype.ext
      apply Subtype.ext
      exact congrArg (fun g : {g : Spec (CommRingCat.of E) ⟶ X //
        g default ∈ (Set.range i.base)ᶜ} => g.val) h
    let : Finite {g : Spec (CommRingCat.of E) ⟶ X // g default ∈ (Set.range i.base)ᶜ} :=
      (hB E j).1
    have hdiff := (Nat.card_le_card_of_injective forget inj).trans (hB E j).2
    calc
      Nat.card (RationalPoint p E) = Nat.card (s ⊕ (sᶜ : Set (RationalPoint p E))) :=
        Nat.card_congr (Equiv.Set.sumCompl s).symm
      _ = Nat.card s + Nat.card (sᶜ : Set (RationalPoint p E)) := Nat.card_sum
      _ ≤ Nat.card (RationalPoint (i ≫ p) E) + B :=
        Nat.add_le_add (Nat.card_congr (rationalPointOpenEquiv p i E).symm).le hdiff
  · let : Infinite (RationalPoint p E) := not_finite_iff_infinite.mp hfin
    rw [Nat.card_eq_zero_of_infinite]
    exact Nat.zero_le _

/-- For an affine scheme the rational points are algebra homomorphisms. -/
noncomputable def rationalPointSpecEquiv (A : Type u) [CommRing A] [Algebra k A] :
    RationalPoint (Spec.map (CommRingCat.ofHom (algebraMap k A))) E ≃ (A →ₐ[k] E) where
  toFun g :=
    { toRingHom := (Spec.preimage g.val).hom
      commutes' := fun a => by
        have hcomp : CommRingCat.ofHom (algebraMap k A) ≫ Spec.preimage g.val =
            CommRingCat.ofHom (algebraMap k E) := by
          apply Spec.map_injective
          rw [Spec.map_comp, Spec.map_preimage]
          exact g.property
        exact congrArg (fun x : CommRingCat.of k ⟶ CommRingCat.of E => x a) hcomp }
  invFun j := ⟨Spec.map (CommRingCat.ofHom j.toRingHom), by
    rw [← Spec.map_comp]
    congr 1
    ext a
    exact j.commutes a⟩
  left_inv g := Subtype.ext (Spec.map_preimage g.val)
  right_inv j := AlgHom.ext fun a => by
    change (Spec.preimage (Spec.map (CommRingCat.ofHom j.toRingHom))) a = j a
    rw [Spec.preimage_map]
    rfl

end Fpt.Rosen
