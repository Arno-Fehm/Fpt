import Fpt.Section01.HeightDepth
import Mathlib.FieldTheory.Perfect

/-! The depth filtration and its filtration laws in Section 1.2. -/
namespace Fpt
noncomputable section
variable {k : Type*} [Field k]

theorem natCast_le_depth_iff (p n : ℕ) (x : RatFunc k) :
    (n : ℕ∞) ≤ depth p x ↔ HasRootAtDepth p x n := by
  constructor
  · intro he
    cases n with
    | zero => exact .zero p x
    | succ n =>
      by_contra h
      have hb : depth p x ≤ (n : ℕ∞) := by
        apply iSup_le
        intro s
        apply ENat.natCast_le_natCast.mpr
        exact Nat.le_of_not_gt (fun hs => h (s.property.lower hs))
      have hh := ENat.natCast_le_natCast.mp (he.trans hb)
      omega
  · intro h
    exact le_iSup (fun s : {d : ℕ // HasRootAtDepth p x d} => (s.val : ℕ∞)) ⟨n,h⟩

theorem depth_eq_of_max {p d : ℕ} {x : RatFunc k} (hx : HasRootAtDepth p x d)
    (hmax : ∀ e, HasRootAtDepth p x e → e ≤ d) : depth p x = (d : ℕ∞) := by
  apply le_antisymm _ ((natCast_le_depth_iff _ _ _).mpr hx)
  apply iSup_le
  exact fun s => ENat.natCast_le_natCast.mpr (hmax _ s.property)

theorem depth_eq_top_iff {p : ℕ} [Fact p.Prime] [CharP k p] [Finite k] (x : RatFunc k) :
    depth p x = ⊤ ↔ IsConstant x := by
  constructor
  · intro ht
    by_contra hn
    obtain ⟨d,y,he,hm,_⟩ := separating_root (p := p) hn
    have h := depth_eq_of_max ⟨y,he⟩ hm
    rw [h] at ht
    exact ENat.natCast_ne_top _ ht
  · rintro ⟨a,rfl⟩
    apply ENat.eq_top_iff_forall_ge.mpr
    intro n
    apply (natCast_le_depth_iff _ _ _).mpr
    obtain ⟨b,hb⟩ := (PerfectRing.bijective_frobenius (R := k) (p := p^n)).surjective a
    change b^(p^n) = a at hb
    exact ⟨RatFunc.C b, by rw [← map_pow, hb]⟩

variable {p : ℕ} [Fact p.Prime] [CharP k p]

theorem HasRootAtDepth.add {x y : RatFunc k} {n : ℕ} :
    HasRootAtDepth p x n → HasRootAtDepth p y n → HasRootAtDepth p (x+y) n := by
  rintro ⟨a,rfl⟩ ⟨b,rfl⟩
  exact ⟨a+b, add_pow_char_pow ..⟩

theorem HasRootAtDepth.sub {x y : RatFunc k} {n : ℕ} :
    HasRootAtDepth p x n → HasRootAtDepth p y n → HasRootAtDepth p (x-y) n := by
  rintro ⟨a,rfl⟩ ⟨b,rfl⟩
  exact ⟨a-b, sub_pow_char_pow ..⟩

omit [Fact p.Prime] [CharP k p] in
theorem HasRootAtDepth.mul {x y : RatFunc k} {n : ℕ} :
    HasRootAtDepth p x n → HasRootAtDepth p y n → HasRootAtDepth p (x*y) n := by
  rintro ⟨a,rfl⟩ ⟨b,rfl⟩
  exact ⟨a*b, mul_pow ..⟩

omit [Fact p.Prime] [CharP k p] in
theorem HasRootAtDepth.div {x y : RatFunc k} {n : ℕ} :
    HasRootAtDepth p x n → HasRootAtDepth p y n → HasRootAtDepth p (x/y) n := by
  rintro ⟨a,rfl⟩ ⟨b,rfl⟩
  exact ⟨a/b, div_pow ..⟩

omit [Fact p.Prime] [CharP k p] in
private theorem min_depth_le_of_roots {x y z : RatFunc k}
    (h : ∀ n, HasRootAtDepth p x n → HasRootAtDepth p y n → HasRootAtDepth p z n) :
    min (depth p x) (depth p y) ≤ depth p z := by
  apply ENat.forall_natCast_le_iff_le.mp
  intro n hn
  rw [le_min_iff] at hn
  simp only [natCast_le_depth_iff] at hn ⊢
  exact h n hn.1 hn.2

theorem min_depth_le_add (x y : RatFunc k) : min (depth p x) (depth p y) ≤ depth p (x+y) :=
  min_depth_le_of_roots (fun _ => HasRootAtDepth.add)

theorem min_depth_le_sub (x y : RatFunc k) : min (depth p x) (depth p y) ≤ depth p (x-y) :=
  min_depth_le_of_roots (fun _ => HasRootAtDepth.sub)

omit [Fact p.Prime] [CharP k p] in
theorem min_depth_le_mul (x y : RatFunc k) : min (depth p x) (depth p y) ≤ depth p (x*y) :=
  min_depth_le_of_roots (fun _ => HasRootAtDepth.mul)

omit [Fact p.Prime] [CharP k p] in
theorem min_depth_le_div (x y : RatFunc k) : min (depth p x) (depth p y) ≤ depth p (x/y) :=
  min_depth_le_of_roots (fun _ => HasRootAtDepth.div)

private theorem eq_min_of_inverse {a b z : ℕ∞} (hne : a ≠ b) (hz : min a b ≤ z)
    (ha : min z b ≤ a) (hb : min z a ≤ b) : z = min a b := by
  apply le_antisymm _ hz
  rcases lt_or_gt_of_ne hne with h|h
  · rw [min_eq_left h.le]
    exact le_of_not_gt (fun hc => (lt_min hc h).not_ge ha)
  · rw [min_eq_right h.le]
    exact le_of_not_gt (fun hc => (lt_min hc h).not_ge hb)

theorem depth_add_of_ne {x y : RatFunc k} (hne : depth p x ≠ depth p y) :
    depth p (x+y) = min (depth p x) (depth p y) := by
  apply eq_min_of_inverse hne (min_depth_le_add x y)
  · simpa using min_depth_le_sub (p := p) (x+y) y
  · simpa using min_depth_le_sub (p := p) (x+y) x

omit [Fact p.Prime] [CharP k p] in
theorem depth_mul_of_ne {x y : RatFunc k} (hx : x ≠ 0) (hy : y ≠ 0)
    (hne : depth p x ≠ depth p y) : depth p (x*y) = min (depth p x) (depth p y) := by
  apply eq_min_of_inverse hne (min_depth_le_mul x y)
  · simpa [hy] using min_depth_le_div (p := p) (x*y) y
  · simpa [hx] using min_depth_le_div (p := p) (x*y) x

end
end Fpt
