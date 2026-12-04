import Fpt.Section03.General.PrimaryRestriction
import Mathlib.Order.KonigLemma
import WeilConjectures.GroupTheory.TateModule

/-! For an abelian group with finite two-torsion, the two-primary subgroup
is finite if and only if its two-adic Tate module vanishes. The converse uses
Kőnig's lemma on the sets of elements of exact order `2^(n+1)`.

We use the integral Tate module from the Weil conjectures library, so that
the criterion applies to maps of Tate modules already available there. -/

namespace Fpt.MilneConstant
open Fpt.Kummer AddCommGroup
noncomputable section

variable {A : Type*} [AddCommGroup A]

/-- Two-torsion of a subgroup embeds in the two-torsion of its ambient group. -/
theorem finite_two_subgroup (S : AddSubgroup A) [Finite (torsionTwo A)] :
    Finite (torsionTwo S) :=
  Finite.of_injective (fun x : torsionTwo S =>
    (⟨x.1.1, congrArg Subtype.val x.2⟩ : torsionTwo A))
    (fun _ _ h => Subtype.ext (Subtype.ext (congrArg (fun t : torsionTwo A => t.1) h)))

theorem finite_of_primary_bounded [Finite (torsionTwo A)]
    (primary : ∀ a : A, ∃ n : ℕ, (2^n : ℕ) • a = 0)
    {m : ℕ} (hm : 0 < m) (bound : ∀ a : A, m • a = 0) : Finite A := by
  have := finite_primary_of_bounded hm bound
  exact Finite.of_injective (fun a : A => (⟨a, primary a⟩ : primaryComponent A 2))
    (fun _ _ h => congrArg Subtype.val h)

private abbrev level (A : Type*) [AddCommGroup A] (n : ℕ) :=
  {x : A // (2^(n+1) : ℕ) • x = 0 ∧ (2^n : ℕ) • x ≠ 0}

private theorem level_finite [Finite (torsionTwo A)] (n : ℕ) : Finite (level A n) := by
  let S := (nsmulAddMonoidHom (α := A) (2^(n+1))).ker
  have bound (x : S) : (2^(n+1) : ℕ) • x = 0 := Subtype.ext x.2
  have := finite_two_subgroup S
  have := finite_of_primary_bounded (fun x : S => ⟨n+1, bound x⟩)
    (pow_pos (by decide : 0 < 2) _) bound
  exact Finite.of_injective (fun x : level A n => (⟨x.1, x.2.1⟩ : S))
    (fun _ _ h => Subtype.ext (congrArg (fun t : S => t.1) h))

private theorem bounded_of_empty_level (n : ℕ) (empty : ¬Nonempty (level A n)) :
    ∀ x : primaryComponent A 2, (2^n : ℕ) • x = 0 := by
  intro x
  have descend (y : A) (hy : (2^(n+1) : ℕ) • y = 0) : (2^n : ℕ) • y = 0 :=
    by_contra fun h => empty ⟨⟨y, hy, h⟩⟩
  have lower (j : ℕ) : (2^(n+j) : ℕ) • x.1 = 0 → (2^n : ℕ) • x.1 = 0 := by
    induction j with
    | zero => simp
    | succ j ih =>
      intro h
      apply ih
      rw [pow_add, mul_comm, mul_nsmul]
      apply descend
      rw [← mul_nsmul, ← pow_add]
      rwa [show j + (n+1) = n + (j+1) by omega]
  obtain ⟨j,hj⟩ := x.2
  apply Subtype.ext
  exact lower j (by rw [pow_add, mul_comm, mul_nsmul, hj, smul_zero])

private def project {i j : ℕ} (h : i ≤ j) (x : level A j) : level A i := by
  refine ⟨(2^(j-i) : ℕ) • x.1, ?_, ?_⟩
  · rw [← mul_nsmul, ← pow_add, show j-i + (i+1) = j+1 by omega]
    exact x.2.1
  · rw [← mul_nsmul, ← pow_add, Nat.sub_add_cancel h]
    exact x.2.2

private theorem exists_nonzero_tate_of_levels [Finite (torsionTwo A)]
    (nonempty : ∀ n : ℕ, Nonempty (level A n)) :
    ∃ t : tateModule 2 A, t ≠ 0 := by
  have (n : ℕ) : Finite (level A n) := level_finite n
  obtain ⟨f,hf⟩ := exists_seq_forall_proj_of_forall_finite (α := level A)
    (fun hij => project hij) (fun {_} x => Subtype.ext (by simp [project]))
    (fun {i j k} hij hjk x => Subtype.ext (by
      dsimp [project]
      rw [← mul_nsmul, ← pow_add, show k-j + (j-i) = k-i by omega]))
    (fun _ _ => Set.toFinite _)
  let a : ℕ → A := Nat.rec 0 (fun n _ => (f n).1)
  have hk : ∀ n : ℕ, (2 : ℤ)^n • a n = 0 := by
    intro n
    cases n with
    | zero => simp [a]
    | succ n => exact_mod_cast (f n).2.1
  have hs : ∀ n : ℕ, (2 : ℤ) • a (n+1) = a n := by
    intro n
    cases n with
    | zero => exact_mod_cast (by simpa using (f 0).2.1 : (2 : ℕ) • (f 0).1 = 0)
    | succ n =>
      have h := congrArg Subtype.val (hf (Nat.le_succ n))
      change (2 : ℤ) • (f (n+1)).1 = (f n).1
      exact_mod_cast (by simpa [project] using h : (2 : ℕ) • (f (n+1)).1 = (f n).1)
  refine ⟨⟨a, hk, hs⟩, fun h => (f 0).2.2 ?_⟩
  have hzero : (f 0).1 = 0 := congrFun (congrArg Subtype.val h) 1
  simpa only [pow_zero, one_smul] using hzero

/-- With finite two-torsion, vanishing of the two-adic Tate module suffices
for finiteness of the entire two-primary subgroup. -/
theorem finite_primary_of_subsingleton_tate [Finite (torsionTwo A)] [Subsingleton (tateModule 2 A)] :
    Finite (primaryComponent A 2) := by
  classical
  have h : ¬ (∀ n : ℕ, Nonempty (level A n)) := fun h =>
    let ⟨_,hn⟩ := exists_nonzero_tate_of_levels h
    hn (Subsingleton.elim _ _)
  obtain ⟨n,hn⟩ := not_forall.mp h
  have := finite_two_subgroup (primaryComponent A 2)
  exact finite_of_primary_bounded
    (fun x : primaryComponent A 2 => let ⟨j,hj⟩ := x.2; ⟨j,Subtype.ext hj⟩)
    (pow_pos (by decide : 0 < 2) n) (bounded_of_empty_level n hn)

private theorem tate_eq_zero_of_nsmul {m : ℕ} (hm : 0 < m) (t : tateModule 2 A)
    (h : ∀ n : ℕ, m • t.1 n = 0) : t = 0 := by
  have H : (m : ℤ_[2]) • t = 0 := by
    rw [Nat.cast_smul_eq_nsmul]
    exact Subtype.ext (funext h)
  exact (smul_eq_zero.mp H).resolve_left (Nat.cast_ne_zero.mpr hm.ne')

/-- Every Tate coordinate lies in the primary component, so finiteness of
that component annihilates the Tate module. -/
theorem subsingleton_tate_of_finite_primary [Finite (primaryComponent A 2)] :
    Subsingleton (tateModule 2 A) := by
  apply (subsingleton_iff_forall_eq 0).mpr
  intro t
  apply tate_eq_zero_of_nsmul (Nat.card_pos (α := primaryComponent A 2))
  intro n
  let x : primaryComponent A 2 := ⟨t.1 n, n, by exact_mod_cast t.2.1 n⟩
  exact congrArg (fun y : primaryComponent A 2 => y.1) (card_nsmul_eq_zero' (x := x))

theorem finite_primary_iff_subsingleton_tate [Finite (torsionTwo A)] :
    Finite (primaryComponent A 2) ↔ Subsingleton (tateModule 2 A) :=
  ⟨fun _ => subsingleton_tate_of_finite_primary, fun _ => finite_primary_of_subsingleton_tate⟩

/-- A homomorphism with kernel killed by a positive integer induces an
injection on integral two-adic Tate modules, even when the kernel is infinite. -/
theorem injective_tate_of_bounded_kernel {B : Type*} [AddCommGroup B] (f : A →+ B)
    {m : ℕ} (hm : 0 < m) (bound : ∀ a : A, f a = 0 → m • a = 0) :
    Function.Injective (tateModule.map (ℓ := 2) f) := by
  intro s t h
  apply sub_eq_zero.mp
  apply tate_eq_zero_of_nsmul hm
  intro n
  apply bound
  change f (s.1 n - t.1 n) = 0
  rw [map_sub]
  exact sub_eq_zero.mpr (congrArg (fun v : tateModule 2 B => v.1 n) h)

end
end Fpt.MilneConstant
