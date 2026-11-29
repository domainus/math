import Math.SplitDivisor

namespace ErdosStraus

private theorem coprime_cast {a b : ℕ} (h : Nat.Coprime a b) :
    IsCoprime (a : ℤ) (b : ℤ) := by
  refine ⟨Nat.gcdA a b, Nat.gcdB a b, ?_⟩
  have he := Nat.gcd_eq_gcd_ab (x := a) (y := b)
  rw [show a.gcd b = 1 from h] at he
  simpa [mul_comm] using he.symm

private theorem eleven_split {p x : ℕ} (hp : p.Prime)
    (hp11 : 11 < p) (hpx : p + 11 = 4*x) :
    (∃ y z : ℕ, x < y ∧ y < z ∧
      4 / (p : ℚ) = 1 / (x : ℚ) + 1 / (y : ℚ) + 1 / (z : ℚ)) ↔
      ∃ r s : ℤ, 0 < r ∧ r < s ∧ IsCoprime r s ∧
        r*s ∣ (p : ℤ)*(x : ℤ) ∧ (11 : ℤ) ∣ r+s := by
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
  exact fixed_first_iff_reduced_coprime_split (k := 1) hp.pos hx (by decide)
    (by positivity) (by decide) hcop' (by omega) (by ring) hsize

/-- When the third candidate is divisible by 3, one prime factor in residue
class 7, 8 or 10 modulo 11 suffices for an ordered completion. -/
theorem fixed_first_eleven_of_prime_factor {p x q : ℕ} (hp : p.Prime)
    (hp11 : 11 < p) (hpx : p + 11 = 4*x) (hx3 : 3 ∣ x)
    (hq : q.Prime) (hqx : q ∣ x)
    (hres : q % 11 = 7 ∨ q % 11 = 8 ∨ q % 11 = 10) :
    ∃ y z : ℕ, x < y ∧ y < z ∧
      4 / (p : ℚ) = 1 / (x : ℚ) + 1 / (y : ℚ) + 1 / (z : ℚ) := by
  apply (eleven_split hp hp11 hpx).mpr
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

private def SquareEleven (a : ℕ) : Prop :=
  a % 11 = 1 ∨ a % 11 = 3 ∨ a % 11 = 4 ∨ a % 11 = 5 ∨ a % 11 = 9

private theorem squareEleven_mul {a b : ℕ}
    (ha : SquareEleven a) (hb : SquareEleven b) : SquareEleven (a*b) := by
  unfold SquareEleven at *
  rw [Nat.mul_mod]
  rcases ha with h | h | h | h | h <;> rcases hb with k | k | k | k | k <;>
    rw [h,k] <;> decide

private theorem squareEleven_of_factors (n : ℕ) (hn : 0 < n)
    (h : ∀ q : ℕ, q.Prime → q ∣ n → SquareEleven q) : SquareEleven n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases h1 : n = 1
    · subst n; exact Or.inl rfl
    obtain ⟨q, hq, ⟨k, hk⟩⟩ := Nat.exists_prime_and_dvd h1
    have hkpos : 0 < k := Nat.pos_of_ne_zero (fun hz => by
      rw [hz, mul_zero] at hk
      omega)
    have hkn : k < n := by
      rw [hk]
      simpa using Nat.mul_lt_mul_of_pos_right hq.one_lt hkpos
    rw [hk]
    exact squareEleven_mul (h q hq ⟨k, hk⟩) (ih k hkn hkpos (fun r hr hrd =>
      h r hr (hrd.trans ⟨q, by simpa [mul_comm] using hk⟩)))

/-- Exact fixed-denominator criterion when 9 divides the third candidate.
The five listed residues are precisely the nonsquares modulo 11. -/
theorem fixed_first_eleven_of_nine_dvd_iff {p x : ℕ} (hp : p.Prime)
    (hp11 : 11 < p) (hpx : p + 11 = 4*x) (hx9 : 9 ∣ x) :
    (∃ y z : ℕ, x < y ∧ y < z ∧
      4 / (p : ℚ) = 1 / (x : ℚ) + 1 / (y : ℚ) + 1 / (z : ℚ)) ↔
    ∃ q : ℕ, q.Prime ∧ q ∣ x ∧
      (q % 11 = 2 ∨ q % 11 = 6 ∨ q % 11 = 7 ∨ q % 11 = 8 ∨ q % 11 = 10) := by
  have hx : 0 < x := by omega
  have h11p : (11 : ℕ).Prime := by decide
  have hnp : ¬ (11 : ℕ) ∣ p := fun hd =>
    (Nat.ne_of_lt hp11) ((Nat.prime_dvd_prime_iff_eq h11p hp).mp hd)
  have hnx : ¬ (11 : ℕ) ∣ x := by
    intro h
    apply hnp
    rcases h with ⟨k, hk⟩
    exact ⟨4*k-1, by omega⟩
  have hsplit := eleven_split hp hp11 hpx
  classical
  constructor
  · intro hex
    by_contra hnone
    have hfac (q : ℕ) (hq : q.Prime) (hd : q ∣ x) : SquareEleven q := by
      have hnot : ¬ (q % 11 = 2 ∨ q % 11 = 6 ∨ q % 11 = 7 ∨ q % 11 = 8 ∨ q % 11 = 10) :=
        fun hn => hnone ⟨q,hq,hd,hn⟩
      have h0 : q % 11 ≠ 0 := fun hz => hnx ((Nat.dvd_of_mod_eq_zero hz).trans hd)
      have hlt : q % 11 < 11 := Nat.mod_lt _ (by decide)
      unfold SquareEleven
      omega
    have hsqx := squareEleven_of_factors x hx hfac
    have hsqp : SquareEleven p := by
      have he : p % 11 = (4*x) % 11 := by omega
      have h := squareEleven_mul (Or.inr (Or.inr (Or.inl rfl)) : SquareEleven 4) hsqx
      simpa only [SquareEleven, ← he] using h
    have hgood (n : ℕ) (hn : 0 < n) (hd : n ∣ p*x) : SquareEleven n :=
      squareEleven_of_factors n hn (by
        intro q hq hqn
        rcases hq.dvd_mul.mp (hqn.trans hd) with hqp | hqx
        · rwa [(Nat.prime_dvd_prime_iff_eq hq hp).mp hqp]
        · exact hfac q hq hqx)
    obtain ⟨r,s,hr,hrs,_,hd,hsum⟩ := hsplit.mp hex
    have hri := Int.toNat_of_nonneg hr.le
    have hsi := Int.toNat_of_nonneg (hr.trans hrs).le
    have hdN : r.toNat*s.toNat ∣ p*x := by
      exact_mod_cast (show (r.toNat : ℤ)*(s.toNat : ℤ) ∣ (p : ℤ)*(x : ℤ) by
        simpa only [hri,hsi] using hd)
    have hsN : 11 ∣ r.toNat+s.toNat := by
      exact_mod_cast (show (11 : ℤ) ∣ (r.toNat : ℤ)+(s.toNat : ℤ) by
        simpa only [hri,hsi] using hsum)
    have hg1 := hgood r.toNat (by omega) ((dvd_mul_right _ _).trans hdN)
    have hg2 := hgood s.toNat (by omega) ((dvd_mul_left _ _).trans hdN)
    have hz := Nat.mod_eq_zero_of_dvd hsN
    rw [Nat.add_mod] at hz
    unfold SquareEleven at hg1 hg2
    omega
  · rintro ⟨q,hq,hqx,hres⟩
    have hx3 : 3 ∣ x := (by decide : 3 ∣ (9 : ℕ)).trans hx9
    rcases hres with h | h | h
    · have h3q : Nat.Coprime 3 q :=
        (Nat.coprime_primes (by decide : Nat.Prime 3) hq).mpr (by omega)
      have h9q : Nat.Coprime 9 q := by
        change Nat.Coprime (3^2) q
        exact h3q.pow_left _
      have hd : (9*q : ℕ) ∣ p*x :=
        (h9q.mul_dvd_of_dvd_of_dvd hx9 hqx).trans (dvd_mul_left _ _)
      have hd' : (9 : ℤ)*(q : ℤ) ∣ (p : ℤ)*(x : ℤ) := by exact_mod_cast hd
      have hm : (q : ℤ) % 11 = 2 := by exact_mod_cast h
      have hqpos : (0 : ℤ) < q := by exact_mod_cast hq.pos
      have hsum : (11 : ℤ) ∣ 9 + (q : ℤ) := ⟨(q : ℤ)/11+1,by omega⟩
      have hc : IsCoprime (9 : ℤ) (q : ℤ) := by exact_mod_cast (coprime_cast h9q)
      apply hsplit.mpr
      by_cases hlt : (q : ℤ) < 9
      · exact ⟨q,9,hqpos,hlt,hc.symm,by simpa [mul_comm] using hd',
          by simpa [add_comm] using hsum⟩
      · exact ⟨9,q,by decide,by omega,hc,hd',hsum⟩
    · have h3q : Nat.Coprime 3 q :=
        (Nat.coprime_primes (by decide : Nat.Prime 3) hq).mpr (by omega)
      have h9q : Nat.Coprime 9 q := by
        change Nat.Coprime (3^2) q
        exact h3q.pow_left _
      have hd : (9*q : ℕ) ∣ p*x :=
        (h9q.mul_dvd_of_dvd_of_dvd hx9 hqx).trans (dvd_mul_left _ _)
      have hd' : (9 : ℤ)*(q : ℤ) ∣ (p : ℤ)*(x : ℤ) := by exact_mod_cast hd
      have hm : (q : ℤ) % 11 = 6 := by exact_mod_cast h
      apply hsplit.mpr
      exact ⟨1,9*q,by decide,by omega,⟨1,0,by ring⟩,
        by simpa only [one_mul] using hd',⟨9*((q : ℤ)/11)+5,by omega⟩⟩
    · exact fixed_first_eleven_of_prime_factor hp hp11 hpx hx3 hq hqx h

/-- Exact third-candidate test for residual primes in the branch `9 ∣ x`. -/
theorem residual840_third_candidate_of_nine_dvd_iff {p : ℕ}
    (hp : p.Prime) (hr : Residual840 (p % 840)) (hx9 : 9 ∣ (p+11)/4) :
    let x := (p+11)/4
    (∃ y z : ℕ, x < y ∧ y < z ∧
      4 / (p : ℚ) = 1 / (x : ℚ) + 1 / (y : ℚ) + 1 / (z : ℚ)) ↔
    ∃ q : ℕ, q.Prime ∧ q ∣ x ∧
      (q % 11 = 2 ∨ q % 11 = 6 ∨ q % 11 = 7 ∨ q % 11 = 8 ∨ q % 11 = 10) := by
  have hp2 := hp.two_le
  dsimp only
  apply fixed_first_eleven_of_nine_dvd_iff hp _ _ hx9
  all_goals obtain h | h | h | h | h | h := hr <;> omega

/-- A fixed first denominator can also be completed by using the factor p
of the reduced denominator. These residue pairs cover the two same-residue
primitive-factor cases of the modulo-11 ratio test. -/
theorem fixed_first_eleven_of_numerator_prime_residues {p x q : ℕ}
    (hp : p.Prime) (hp11 : 11 < p) (hpx : p + 11 = 4*x) (hx3 : 3 ∣ x)
    (hq : q.Prime) (hqx : q ∣ x)
    (hres : (p % 11 = 4 ∧ q % 11 = 2) ∨ (p % 11 = 3 ∧ q % 11 = 6)) :
    ∃ y z : ℕ, x < y ∧ y < z ∧
      4 / (p : ℚ) = 1 / (x : ℚ) + 1 / (y : ℚ) + 1 / (z : ℚ) := by
  apply (eleven_split hp hp11 hpx).mpr
  have hthree : (3 : ℕ).Prime := by decide
  have hnp : ¬ (3 : ℕ) ∣ p := fun hd =>
    (Nat.ne_of_lt (by omega : 3 < p)) ((Nat.prime_dvd_prime_iff_eq hthree hp).mp hd)
  have hq3 : q ≠ 3 := by
    rcases hres with ⟨_,hh⟩ | ⟨_,hh⟩ <;> omega
  have hnq : ¬ (3 : ℕ) ∣ q := fun hd =>
    hq3 ((Nat.prime_dvd_prime_iff_eq hthree hq).mp hd).symm
  have h3q : Nat.Coprime 3 q := hthree.coprime_iff_not_dvd.mpr hnq
  have h3pq : Nat.Coprime 3 (p*q) :=
    hthree.coprime_iff_not_dvd.mpr fun hd => (hthree.dvd_mul.mp hd).elim hnp hnq
  have ha : (3*q : ℕ) ∣ x := h3q.mul_dvd_of_dvd_of_dvd hx3 hqx
  have hdN : 3*(p*q) ∣ p*x := by
    simpa only [mul_left_comm] using (Nat.mul_dvd_mul_left p ha)
  have hd : (3 : ℤ)*((p : ℤ)*(q : ℤ)) ∣ (p : ℤ)*(x : ℤ) := by exact_mod_cast hdN
  have hc : IsCoprime (3 : ℤ) ((p : ℤ)*(q : ℤ)) := by
    exact_mod_cast (coprime_cast h3pq)
  have hgt : 3 < p*q := by
    exact lt_of_lt_of_le (by omega : 3 < p)
      (by simpa using Nat.mul_le_mul_left p hq.pos)
  have hgt' : (3 : ℤ) < (p : ℤ)*(q : ℤ) := by exact_mod_cast hgt
  rcases hres with ⟨hp4,hq2⟩ | ⟨hp3,hq6⟩
  · have hm : (p*q) % 11 = 8 := by rw [Nat.mul_mod,hp4,hq2]
    have hm' : ((p : ℤ)*(q : ℤ)) % 11 = 8 := by exact_mod_cast hm
    exact ⟨3,(p : ℤ)*q,by decide,hgt',hc,hd,
      ⟨((p : ℤ)*q)/11+1,by omega⟩⟩
  · have hm : (p*q) % 11 = 7 := by rw [Nat.mul_mod,hp3,hq6]
    have hm' : ((p : ℤ)*(q : ℤ)) % 11 = 7 := by exact_mod_cast hm
    exact ⟨1,3*((p : ℤ)*q),by decide,by omega,⟨1,0,by ring⟩,
      by simpa only [one_mul] using hd,⟨3*((p : ℤ)*q/11)+2,by omega⟩⟩

/-- The two same-residue thin cases, allowing the same prime twice. -/
theorem fixed_first_eleven_of_same_primitive_residue {p x q t m : ℕ}
    (hp : p.Prime) (hp11 : 11 < p) (hpx : p + 11 = 4*x)
    (hfac : x = 3*q*t*m) (hq : q.Prime) (hm : m % 11 = 1)
    (hres : (q % 11 = 2 ∧ t % 11 = 2) ∨ (q % 11 = 6 ∧ t % 11 = 6)) :
    ∃ y z : ℕ, x < y ∧ y < z ∧
      4 / (p : ℚ) = 1 / (x : ℚ) + 1 / (y : ℚ) + 1 / (z : ℚ) := by
  have hx3 : 3 ∣ x := ⟨q*t*m, by rw [hfac]; ring⟩
  have hqx : q ∣ x := ⟨3*t*m, by rw [hfac]; ring⟩
  have hpm : p % 11 = (4*x) % 11 := by omega
  rw [Nat.mul_mod 4 x 11, hfac, Nat.mul_mod (3*q*t) m 11,
    Nat.mul_mod (3*q) t 11, Nat.mul_mod 3 q 11, hm] at hpm
  apply fixed_first_eleven_of_numerator_prime_residues hp hp11 hpx hx3 hq hqx
  rcases hres with ⟨h1,h2⟩ | ⟨h1,h2⟩
  · rw [h1,h2] at hpm
    exact Or.inl ⟨hpm,h1⟩
  · rw [h1,h2] at hpm
    exact Or.inr ⟨hpm,h1⟩

end ErdosStraus
