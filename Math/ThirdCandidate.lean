import Math.SplitDivisor

namespace ErdosStraus

private theorem coprime_cast {a b : ℕ} (h : Nat.Coprime a b) :
    IsCoprime (a : ℤ) (b : ℤ) := by
  refine ⟨Nat.gcdA a b, Nat.gcdB a b, ?_⟩
  have he := Nat.gcd_eq_gcd_ab (x := a) (y := b)
  rw [show a.gcd b = 1 from h] at he
  simpa [mul_comm] using he.symm

/-- When the third candidate is divisible by 3, one prime factor in residue
class 7, 8 or 10 modulo 11 suffices for an ordered completion. -/
theorem fixed_first_eleven_of_prime_factor {p x q : ℕ} (hp : p.Prime)
    (hp11 : 11 < p) (hpx : p + 11 = 4*x) (hx3 : 3 ∣ x)
    (hq : q.Prime) (hqx : q ∣ x)
    (hres : q % 11 = 7 ∨ q % 11 = 8 ∨ q % 11 = 10) :
    ∃ y z : ℕ, x < y ∧ y < z ∧
      4 / (p : ℚ) = 1 / (x : ℚ) + 1 / (y : ℚ) + 1 / (z : ℚ) := by
  have hx : 0 < x := by omega
  have hp11prime : (11 : ℕ).Prime := by decide
  have hnp : ¬ (11 : ℕ) ∣ p := fun hd =>
    (Nat.ne_of_lt hp11) ((Nat.prime_dvd_prime_iff_eq hp11prime hp).mp hd)
  have hnx : ¬ (11 : ℕ) ∣ x := by
    intro h
    apply hnp
    rcases h with ⟨k, hk⟩
    exact ⟨4*k-1, by omega⟩
  have hcop : Nat.Coprime 11 (p*x) :=
    (hp11prime.coprime_iff_not_dvd).mpr fun h =>
      (hp11prime.dvd_mul.mp h).elim hnp hnx
  have hcop' : IsCoprime (11 : ℤ) ((p : ℤ)*(x : ℤ)) := by
    exact_mod_cast (coprime_cast hcop)
  have hpx' : (p : ℤ) + 11 = 4*(x : ℤ) := by exact_mod_cast hpx
  have hsize : 11*(x : ℤ) < (p : ℤ)*(x : ℤ) :=
    mul_lt_mul_of_pos_right (by exact_mod_cast hp11) (by exact_mod_cast hx)
  apply (fixed_first_iff_reduced_coprime_split (k := 1) hp.pos hx (by decide)
    (by positivity) (by decide) hcop' (by omega) (by ring) hsize).mpr
  have hqgt : 3 < q := by omega
  have hqgt' : (3 : ℤ) < q := by exact_mod_cast hqgt
  have h3q : Nat.Coprime 3 q :=
    (Nat.coprime_primes (by decide : Nat.Prime 3) hq).mpr (by omega)
  have hd : (3*q : ℕ) ∣ p*x := (h3q.mul_dvd_of_dvd_of_dvd hx3 hqx).trans (dvd_mul_left _ _)
  have hd' : (3 : ℤ)*(q : ℤ) ∣ (p : ℤ)*(x : ℤ) := by exact_mod_cast hd
  have hqd : (q : ℤ) ∣ (p : ℤ)*(x : ℤ) := by
    exact_mod_cast hqx.trans (dvd_mul_left x p)
  rcases hres with h | h | h
  · have hm : (q : ℤ) % 11 = 7 := by exact_mod_cast h
    exact ⟨1, 3*q, by decide, by omega, ⟨1,0,by ring⟩,
      by simpa only [one_mul] using hd', ⟨3*((q : ℤ)/11)+2,by omega⟩⟩
  · have hm : (q : ℤ) % 11 = 8 := by exact_mod_cast h
    exact ⟨3, q, by decide, hqgt', coprime_cast h3q, hd', ⟨(q : ℤ)/11+1,by omega⟩⟩
  · have hm : (q : ℤ) % 11 = 10 := by exact_mod_cast h
    exact ⟨1, q, by decide, by omega, ⟨1,0,by ring⟩,
      by simpa only [one_mul] using hqd, ⟨(q : ℤ)/11+1,by omega⟩⟩

/-- Sufficient third-candidate test in the six residual classes modulo 840. -/
theorem residual840_third_candidate_of_prime_factor {p q : ℕ}
    (hp : p.Prime) (hr : Residual840 (p % 840)) (hq : q.Prime)
    (hqx : q ∣ (p+11)/4) (hres : q % 11 = 7 ∨ q % 11 = 8 ∨ q % 11 = 10) :
    let x := (p+11)/4
    ∃ y z : ℕ, x < y ∧ y < z ∧
      4 / (p : ℚ) = 1 / (x : ℚ) + 1 / (y : ℚ) + 1 / (z : ℚ) := by
  have hp2 := hp.two_le
  dsimp only
  apply fixed_first_eleven_of_prime_factor hp _ _ _ hq hqx hres
  all_goals obtain h | h | h | h | h | h := hr <;> omega

end ErdosStraus
