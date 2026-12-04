import Mathlib.NumberTheory.Multiplicity
import Mathlib.Data.Nat.ModEq
import Mathlib.Data.Fintype.Fin
import Mathlib.Tactic.NormNum

/-! The powers used to choose the exponents in the first packing congruence.
The modulus is a power of 2 for odd characteristic, and a power of 3 in
characteristic 2. -/

namespace Fpt.Pasten

def rho (p : ℕ) := if p=2 then 3 else 2
def nu (p : ℕ) := padicValNat (rho p) (p^2-1)
def lambda (p : ℕ) := (rho p)^(nu p)

private theorem cover_principal_units {a L t : ℕ} (hL : 1<L) (ht : 0<t)
    (ha : a ≡ 1 [MOD L]) (hcop : (L*t).Coprime a)
    (order : ∀ n : ℕ, a^n ≡ 1 [MOD L*t] ↔ t ∣ n) (b : ℕ) (hb : b ≡ 1 [MOD L]) :
    ∃ i : ℕ, a^i ≡ b [MOD L*t] := by
  let M := L*t
  have hM : 0<M := Nat.mul_pos (by omega) ht
  have hd : L ∣ M := dvd_mul_right _ _
  let project := fun x : ℕ =>
    (⟨x%M/L,(Nat.div_lt_iff_lt_mul (by omega : 0<L)).mpr
      (by rw [Nat.mul_comm]; exact Nat.mod_lt x hM)⟩ : Fin t)
  have reconstruct {x y : ℕ} (hx : x≡1 [MOD L]) (hy : y≡1 [MOD L])
      (e : project x=project y) : x≡y [MOD M] := by
    have hx' : (x%M)%L=1 := (Nat.mod_mod_of_dvd x hd).trans (Eq.trans hx (Nat.mod_eq_of_lt hL))
    have hy' : (y%M)%L=1 := (Nat.mod_mod_of_dvd y hd).trans (Eq.trans hy (Nat.mod_eq_of_lt hL))
    have hxy : x%M/L=y%M/L := congrArg Fin.val e
    change x%M=y%M
    calc
      _ = (x%M)%L+L*(x%M/L) := (Nat.mod_add_div ..).symm
      _ = (y%M)%L+L*(y%M/L) := by rw [hx',hy',hxy]
      _ = _ := Nat.mod_add_div ..
  have in_part (n : ℕ) : a^n≡1 [MOD L] := by simpa using ha.pow n
  have no_collision {i j : Fin t} (hij : i<j) (he : a^(i:ℕ)≡a^(j:ℕ) [MOD M]) : False := by
    have hij' : (i:ℕ)<j := hij
    have hdiff : (i:ℕ)+(j-i)=j := by omega
    have hm : a^(i:ℕ)*1 ≡ a^(i:ℕ)*a^((j:ℕ)-i) [MOD M] := by
      rw [mul_one,← pow_add,hdiff]
      exact he
    have hcancel := Nat.ModEq.cancel_left_of_coprime (hcop.pow_right (i:ℕ)).gcd_eq_one hm
    have hdiv := (order _).mp hcancel.symm
    have hge := Nat.le_of_dvd (by omega : 0<(j:ℕ)-i) hdiv
    omega
  let f := fun i : Fin t => project (a^(i:ℕ))
  have hinj : Function.Injective f := by
    intro i j h
    have he := reconstruct (in_part i) (in_part j) h
    rcases lt_trichotomy i j with hlt|heq|hgt
    · exact (no_collision hlt he).elim
    · exact heq
    · exact (no_collision hgt he.symm).elim
  obtain ⟨i,hi⟩ := Finite.surjective_of_injective hinj (project b)
  exact ⟨i, reconstruct (in_part i) hb hi⟩

private theorem valuation_two {a : ℕ} (ha : 1<a) (h4 : 4 ∣ a-1) (ha₂ : ¬2 ∣ a)
    {n : ℕ} (hn : n ≠ 0) :
    padicValNat 2 (a^n-1) = padicValNat 2 (a-1) + padicValNat 2 n := by
  have hpow : 1 < a^n := one_lt_pow₀ ha hn
  have h₄ : (4:ℤ) ∣ (a:ℤ)-1 := by
    rw [← Nat.cast_one,← Nat.cast_sub ha.le]
    exact_mod_cast h4
  have h₂ : ¬ (2:ℤ) ∣ (a:ℤ) := by exact_mod_cast ha₂
  have hz := Int.two_pow_sub_pow' (x := (a:ℤ)) (y := 1) n h₄ h₂
  simp only [one_pow] at hz
  rw [← Nat.cast_pow,← Nat.cast_one,← Nat.cast_sub hpow.le,← Nat.cast_sub ha.le] at hz
  rw [← Nat.cast_inj (R := ℕ∞),Nat.cast_add]
  rw [padicValNat_eq_emultiplicity (Nat.sub_ne_zero_of_lt hpow),
    padicValNat_eq_emultiplicity (Nat.sub_ne_zero_of_lt ha),padicValNat_eq_emultiplicity hn]
  exact_mod_cast hz

theorem rho_prime (p : ℕ) : (rho p).Prime := by unfold rho; split <;> decide

theorem rho_coprime {p : ℕ} (hp : p.Prime) : (rho p).Coprime p := by
  apply (Nat.coprime_primes (rho_prime p) hp).mpr
  unfold rho
  split <;> omega

theorem rho_dvd {p : ℕ} (hp : p.Prime) : rho p ∣ p^2-1 := by
  by_cases hp₂ : p=2
  · subst p
    decide
  · rw [rho,ite_eq_right hp₂]
    exact dvd_trans (by decide : 2 ∣ 8) (Nat.eight_dvd_sq_sub_one_of_odd (hp.odd_of_ne_two hp₂))

theorem lifting {p n : ℕ} (hp : p.Prime) (hn : n ≠ 0) :
    padicValNat (rho p) ((p^2)^n-1) = nu p + padicValNat (rho p) n := by
  have hlt : 1<p^2 := one_lt_pow₀ hp.one_lt (by decide)
  by_cases hp₂ : p = 2
  · subst p
    have h := padicValNat.pow_sub_pow (p := 3) (by decide : Odd 3)
      (x := 4) (y := 1) (by decide) (by decide) (by decide) hn
    simpa [rho,nu] using h
  · have h₄ := dvd_trans (by decide : 4 ∣ 8) (Nat.eight_dvd_sq_sub_one_of_odd (hp.odd_of_ne_two hp₂))
    have h₂ : ¬ 2 ∣ p^2 := fun h => (Nat.prime_two.coprime_iff_not_dvd.mp
      ((Nat.coprime_primes Nat.prime_two hp).mpr (Ne.symm hp₂))) (Nat.prime_two.dvd_of_dvd_pow h)
    simpa [rho,nu,hp₂] using valuation_two hlt h₄ h₂ hn

theorem exists_power_mod {p : ℕ} (hp : p.Prime) (k b : ℕ) (hb : b ≡ 1 [MOD lambda p]) :
    ∃ e : ℕ, p^e ≡ b [MOD (rho p)^(nu p+k)] := by
  let r := rho p
  have hr : r.Prime := rho_prime _
  let : Fact r.Prime := ⟨hr⟩
  have ha : 1<p^2 := one_lt_pow₀ hp.one_lt (by decide)
  have hnz := Nat.sub_ne_zero_of_lt ha
  have hv : 0<nu p := by
    change 0<padicValNat r _
    exact (padicValNat_dvd_iff_le (p := r) hnz).mp (by simpa using rho_dvd hp)
  have hL : 1<lambda p := one_lt_pow₀ hr.one_lt hv.ne'
  have hbase : p^2 ≡ 1 [MOD lambda p] := by
    apply (Nat.modEq_iff_dvd' ha.le).mpr ?_ |>.symm
    exact (padicValNat_dvd_iff_le (p := r) hnz).mpr le_rfl
  have hcop : (lambda p * r^k).Coprime (p^2) :=
    ((rho_coprime hp).pow_left _).mul_left ((rho_coprime hp).pow_left _) |>.pow_right _
  have order (n : ℕ) : (p^2)^n ≡ 1 [MOD lambda p*r^k] ↔ r^k ∣ n := by
    by_cases hn : n=0
    · simp [hn,Nat.ModEq.refl]
    · have ha' : 1<(p^2)^n := one_lt_pow₀ ha hn
      rw [Nat.ModEq.comm, Nat.modEq_iff_dvd' ha'.le]
      change r^(nu p)*r^k ∣ (p^2)^n-1 ↔ _
      rw [← pow_add,padicValNat_dvd_iff_le (Nat.sub_ne_zero_of_lt ha'),
        padicValNat_dvd_iff_le hn,lifting hp hn]
      exact Nat.add_le_add_iff_left
  obtain ⟨e,he⟩ := cover_principal_units hL (pow_pos hr.pos k) hbase hcop order b hb
  refine ⟨2*e,?_⟩
  change p^(2*e) ≡ b [MOD r^(nu p+k)]
  rw [pow_mul,pow_add]
  exact he

end Fpt.Pasten
