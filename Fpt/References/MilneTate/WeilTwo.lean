import Fpt.References.MilneLocalEuler.PermutationSplitting
import Fpt.References.MilneLocalEuler.QuadraticCharacters
import Mathlib.GroupTheory.SpecificGroups.KleinFour

/-! In additive sign coordinates, the Weil pairing on a group of four
geometric two-torsion points is the unique nondegenerate alternating form:
its value on independent points is one. The intrinsic formula is invariant
under every additive isomorphism. -/

namespace Fpt.MilneTate
noncomputable section

/-- The two signs in additive coordinates, with trivial Galois action. -/
def MuTwo := ZMod 2
instance : AddCommGroup MuTwo := inferInstanceAs (AddCommGroup (ZMod 2))
instance : TopologicalSpace MuTwo := ⊥
instance : DiscreteTopology MuTwo := ⟨rfl⟩
instance : IsTopologicalAddGroup MuTwo := by infer_instance
instance {G : Type*} [Group G] : DistribMulAction G MuTwo where
  smul _ x := x
  one_smul _ := rfl
  mul_smul _ _ _ := rfl
  smul_zero _ := rfl
  smul_add _ _ _ := rfl
instance {G : Type*} [Group G] [TopologicalSpace G] : ContinuousSMul G MuTwo := ⟨continuous_snd⟩
@[simp] theorem smul_muTwo {G : Type*} [Group G] (g : G) (z : MuTwo) : g • z = z := rfl

/-- Realization of a sign as an actual unit of the field. -/
def muTwoSign (F : Type*) [Field F] : MuTwo →+ Additive Fˣ :=
  (Fpt.MilneLocalEuler.signUnit F).toAdditive

section Pairing
variable {V W : Type*} [AddCommGroup V] [AddCommGroup W]

private def bit [DecidableEq V] (x y : V) : ZMod 2 :=
  if x = 0 ∨ y = 0 ∨ x = y then 0 else 1

private theorem bit_map [DecidableEq V] [DecidableEq W] (e : V ≃+ W) (x y : V) :
    bit (e x) (e y) = bit x y := by
  simp only [bit, map_eq_zero_iff _ e.injective, e.injective.eq_iff]

private theorem plane_add : ∀ x y z : ZMod 2 × ZMod 2, bit (x+y) z = bit x z + bit y z := by decide

private theorem bit_add [DecidableEq V] [IsAddKleinFour V] (x y z : V) :
    bit (x+y) z = bit x z + bit y z := by
  obtain ⟨e⟩ := IsAddKleinFour.nonempty_addEquiv (G₁ := V) (G₂ := ZMod 2 × ZMod 2)
  simpa only [← map_add, bit_map] using plane_add (e x) (e y) (e z)

private theorem bit_comm [DecidableEq V] (x y : V) : bit x y = bit y x := by
  unfold bit
  grind

/-- The canonical alternating pairing written as a homomorphism in both variables. -/
def weilTwo (V : Type*) [AddCommGroup V] [IsAddKleinFour V] : V →+ V →+ MuTwo := by
  classical
  refine {
    toFun := fun x => {
      toFun := fun y => bit x y
      map_zero' := by change bit x 0 = 0; simp [bit]
      map_add' := fun y z => by
        change bit x (y+z) = bit x y + bit x z
        rw [bit_comm x, bit_add, bit_comm y, bit_comm z] }
    map_zero' := AddMonoidHom.ext fun x => by change bit 0 x = 0; simp [bit]
    map_add' := fun x y => AddMonoidHom.ext fun z => bit_add x y z }

open scoped Classical in
theorem weilTwo_apply [IsAddKleinFour V] (x y : V) :
    (weilTwo V x y : ZMod 2) = if x = 0 ∨ y = 0 ∨ x = y then (0 : ZMod 2) else (1 : ZMod 2) := by
  classical
  rfl

theorem weilTwo_preserved [IsAddKleinFour V] [IsAddKleinFour W] (e : V ≃+ W) (x y : V) :
    weilTwo W (e x) (e y) = weilTwo V x y := by
  classical
  exact bit_map e x y

theorem weilTwo_alternating [IsAddKleinFour V] (x : V) : weilTwo V x x = 0 := by
  change (weilTwo V x x : ZMod 2) = 0
  simp [weilTwo_apply]
  rfl

private theorem plane_nondegenerate : ∀ x : ZMod 2 × ZMod 2, (∀ y, bit x y = 0) → x = 0 := by decide

/-- Every nonzero vector is detected by the two-Weil pairing. -/
theorem weilTwo_nondegenerate [IsAddKleinFour V] (x : V) (h : ∀ y, weilTwo V x y = 0) : x = 0 := by
  classical
  obtain ⟨e⟩ := IsAddKleinFour.nonempty_addEquiv (G₁ := V) (G₂ := ZMod 2 × ZMod 2)
  apply (map_eq_zero_iff e e.injective).mp
  apply plane_nondegenerate
  intro y
  obtain ⟨y,rfl⟩ := e.surjective y
  exact (bit_map e x y).trans (h y)

private theorem plane_spanned (x y r : ZMod 2 × ZMod 2) (hx : x ≠ 0) (hy : y ≠ 0)
    (hxy : x ≠ y) : r = 0 ∨ r = x ∨ r = y ∨ r = x + y := by
  have h : ∀ x y r : ZMod 2 × ZMod 2,
      x = 0 ∨ y = 0 ∨ x = y ∨ r = 0 ∨ r = x ∨ r = y ∨ r = x + y := by decide
  simpa only [hx, hy, hxy, false_or] using h x y r

/-- Characterization independent of coordinates or a construction of the
Weil pairing by divisors. Every nondegenerate alternating form over the
two signs equals the explicit form on geometric two-torsion. -/
theorem weilTwo_unique [IsAddKleinFour V] (p : V →+ V →+ MuTwo)
    (alt : ∀ x, p x x = 0) (nd : ∀ x, (∀ y, p x y = 0) → x = 0) : p = weilTwo V := by
  classical
  obtain ⟨e⟩ := IsAddKleinFour.nonempty_addEquiv (G₁ := V) (G₂ := ZMod 2 × ZMod 2)
  ext x y
  change (p x y : ZMod 2) = (weilTwo V x y : ZMod 2)
  rw [weilTwo_apply]
  split
  · rename_i h
    rcases h with rfl | rfl | rfl
    · exact congrArg (fun f : V →+ MuTwo => f y) p.map_zero
    · exact (p x).map_zero
    · exact alt x
  · rename_i h
    push Not at h
    have hn : p x y ≠ 0 := by
      intro hz
      apply h.1
      apply nd x
      intro r
      have all := plane_spanned (e x) (e y) (e r)
        ((map_ne_zero_iff e e.injective).mpr h.1) ((map_ne_zero_iff e e.injective).mpr h.2.1)
        (e.injective.ne h.2.2)
      simp only [← map_add, map_eq_zero_iff _ e.injective, e.injective.eq_iff] at all
      rcases all with hr | hr | hr | hr
      · rw [hr, map_zero]
      · rw [hr, alt]
      · rw [hr, hz]
      · rw [hr, map_add, alt, hz, zero_add]
    exact (by decide : ∀ c : ZMod 2, c ≠ 0 → c = 1) _ hn

theorem weilTwo_equivariant {G : Type*} [Group G] [DistribMulAction G V] [IsAddKleinFour V]
    (g : G) (x y : V) : weilTwo V (g • x) (g • y) = g • weilTwo V x y :=
  weilTwo_preserved (DistribMulAction.toAddEquiv V g) x y

/-- Every four-element elementary two-group admits the preceding construction. -/
theorem kleinFour_of_card [Module (ZMod 2) V] (h : Nat.card V = 4) : IsAddKleinFour V := by
  have : Finite V := Nat.finite_of_card_ne_zero (h ▸ (by decide : (4 : ℕ) ≠ 0))
  have : Nontrivial V := Finite.one_lt_card_iff_nontrivial.mp (by omega)
  exact ⟨h, (AddMonoid.exponent_eq_prime_iff Nat.prime_two).mpr fun x hx =>
    addOrderOf_eq_prime (by simpa only [two_nsmul] using ZModModule.add_self x) hx⟩

end Pairing
end
end Fpt.MilneTate
