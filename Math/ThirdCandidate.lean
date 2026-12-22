import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Finset.Range
import Math.SplitDivisor
import Mathlib.Data.Nat.Factors
import Mathlib.Data.Multiset.AddSub
import Mathlib.Data.List.Perm.Subperm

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

/-- Membership in the nonzero square residues modulo 11. -/
def SquareEleven (a : ℕ) : Prop :=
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

/-- Any ordered completion at the third candidate requires a prime factor
of x in a nonsquare class modulo 11, even when 9 does not divide x. -/
theorem fixed_first_eleven_requires_nonsquare_factor {p x : ℕ} (hp : p.Prime)
    (hp11 : 11 < p) (hpx : p + 11 = 4*x)
    (hex : ∃ y z : ℕ, x < y ∧ y < z ∧
      4 / (p : ℚ) = 1 / (x : ℚ) + 1 / (y : ℚ) + 1 / (z : ℚ)) :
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

/-- Exact fixed-denominator criterion when 9 divides the third candidate.
The five listed residues are precisely the nonsquares modulo 11. -/
theorem fixed_first_eleven_of_nine_dvd_iff {p x : ℕ} (hp : p.Prime)
    (hp11 : 11 < p) (hpx : p + 11 = 4*x) (hx9 : 9 ∣ x) :
    (∃ y z : ℕ, x < y ∧ y < z ∧
      4 / (p : ℚ) = 1 / (x : ℚ) + 1 / (y : ℚ) + 1 / (z : ℚ)) ↔
    ∃ q : ℕ, q.Prime ∧ q ∣ x ∧
      (q % 11 = 2 ∨ q % 11 = 6 ∨ q % 11 = 7 ∨ q % 11 = 8 ∨ q % 11 = 10) := by
  have hsplit := eleven_split hp hp11 hpx
  constructor
  · exact fixed_first_eleven_requires_nonsquare_factor hp hp11 hpx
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

private theorem eleven_of_unordered_split {p x r s : ℕ} (hp : p.Prime)
    (hp11 : 11 < p) (hpx : p + 11 = 4*x)
    (hr : 0 < r) (hs : 0 < s) (hc : Nat.Coprime r s)
    (hd : r*s ∣ p*x) (hm : 11 ∣ r+s) :
    ∃ y z : ℕ, x < y ∧ y < z ∧
      4 / (p : ℚ) = 1 / (x : ℚ) + 1 / (y : ℚ) + 1 / (z : ℚ) := by
  have hne : r ≠ s := by
    intro he
    subst s
    have he : r = 1 := by simpa [Nat.Coprime] using hc
    omega
  have hr' : (0 : ℤ) < r := by exact_mod_cast hr
  have hs' : (0 : ℤ) < s := by exact_mod_cast hs
  have hd' : (r : ℤ)*(s : ℤ) ∣ (p : ℤ)*(x : ℤ) := by exact_mod_cast hd
  have hm' : (11 : ℤ) ∣ (r : ℤ)+(s : ℤ) := by exact_mod_cast hm
  have hc' := coprime_cast hc
  apply (eleven_split hp hp11 hpx).mpr
  by_cases hl : r < s
  · exact ⟨r,s,hr',by exact_mod_cast hl,hc',hd',hm'⟩
  · have hl' : s < r := by omega
    exact ⟨s,r,hs',by exact_mod_cast hl',hc'.symm,
      by simpa only [mul_comm (s : ℤ) r] using hd',
      by simpa only [add_comm (s : ℤ) r] using hm'⟩

/-- A second, distinct prime in a nonidentity square class, together with
a prime in primitive residue class 2 or 6, gives a third-candidate completion. -/
theorem fixed_first_eleven_of_distinct_square_factor {p x a q : ℕ}
    (hp : p.Prime) (hp11 : 11 < p) (hpx : p + 11 = 4*x) (hx3 : 3 ∣ x)
    (ha : a.Prime) (hax : a ∣ x) (ha3 : a ≠ 3) (hq : q.Prime) (hqx : q ∣ x)
    (har : a % 11 = 3 ∨ a % 11 = 4 ∨ a % 11 = 5 ∨ a % 11 = 9)
    (hqr : q % 11 = 2 ∨ q % 11 = 6) :
    ∃ y z : ℕ, x < y ∧ y < z ∧
      4 / (p : ℚ) = 1 / (x : ℚ) + 1 / (y : ℚ) + 1 / (z : ℚ) := by
  have h3 : (3 : ℕ).Prime := by decide
  have hq3 : q ≠ 3 := by omega
  have haq : a ≠ q := by
    intro he
    subst q
    omega
  have c3a := (Nat.coprime_primes h3 ha).mpr ha3.symm
  have c3q := (Nat.coprime_primes h3 hq).mpr hq3.symm
  have caq := (Nat.coprime_primes ha hq).mpr haq
  have hdiv : 3*a*q ∣ x :=
    (Nat.coprime_mul_iff_left.mpr ⟨c3q,caq⟩).mul_dvd_of_dvd_of_dvd
      (c3a.mul_dvd_of_dvd_of_dvd hx3 hax) hqx
  obtain ⟨m,hm⟩ := hdiv
  have hap := ha.pos
  have hqp := hq.pos
  rcases har with har | har | har | har <;> rcases hqr with hqr | hqr
  · apply eleven_of_unordered_split (r := q) (s := 3*a) hp hp11 hpx
      (by positivity) (by positivity) (Nat.coprime_mul_iff_right.mpr ⟨c3q.symm,caq.symm⟩) ⟨p*m,by rw [hm]; ring⟩
    apply Nat.dvd_of_mod_eq_zero
    rw [Nat.add_mod,Nat.mul_mod 3 a 11,har,hqr]
  · apply eleven_of_unordered_split (r := 1) (s := 3*a*q) hp hp11 hpx
      (by positivity) (by positivity) (Nat.coprime_one_left _) ⟨p*m,by rw [hm]; ring⟩
    apply Nat.dvd_of_mod_eq_zero
    rw [Nat.add_mod,Nat.mul_mod (3*a) q 11,Nat.mul_mod 3 a 11,har,hqr]
  · apply eleven_of_unordered_split (r := 3) (s := a*q) hp hp11 hpx
      (by positivity) (by positivity) (Nat.coprime_mul_iff_right.mpr ⟨c3a,c3q⟩) ⟨p*m,by rw [hm]; ring⟩
    apply Nat.dvd_of_mod_eq_zero
    rw [Nat.add_mod,Nat.mul_mod a q 11,har,hqr]
  · apply eleven_of_unordered_split (r := a) (s := 3*q) hp hp11 hpx
      (by positivity) (by positivity) (Nat.coprime_mul_iff_right.mpr ⟨c3a.symm,caq⟩) ⟨p*m,by rw [hm]; ring⟩
    apply Nat.dvd_of_mod_eq_zero
    rw [Nat.add_mod,Nat.mul_mod 3 q 11,har,hqr]
  · apply eleven_of_unordered_split (r := 1) (s := a*q) hp hp11 hpx
      (by positivity) (by positivity) (Nat.coprime_one_left _) ⟨3*p*m,by rw [hm]; ring⟩
    apply Nat.dvd_of_mod_eq_zero
    rw [Nat.add_mod,Nat.mul_mod a q 11,har,hqr]
  · apply eleven_of_unordered_split (r := q) (s := a) hp hp11 hpx
      (by positivity) (by positivity) (caq.symm) ⟨3*p*m,by rw [hm]; ring⟩
    apply Nat.dvd_of_mod_eq_zero
    rw [Nat.add_mod,har,hqr]
  · apply eleven_of_unordered_split (r := q) (s := a) hp hp11 hpx
      (by positivity) (by positivity) (caq.symm) ⟨3*p*m,by rw [hm]; ring⟩
    apply Nat.dvd_of_mod_eq_zero
    rw [Nat.add_mod,har,hqr]
  · apply eleven_of_unordered_split (r := 1) (s := a*q) hp hp11 hpx
      (by positivity) (by positivity) (Nat.coprime_one_left _) ⟨3*p*m,by rw [hm]; ring⟩
    apply Nat.dvd_of_mod_eq_zero
    rw [Nat.add_mod,Nat.mul_mod a q 11,har,hqr]

/-- The four possible residue pairs from three primitive prime-factor
occurrences, grouped into the class-2 product a and the class-6 product b. -/
theorem fixed_first_eleven_of_three_primitive_products {p x a b : ℕ}
    (hp : p.Prime) (hp11 : 11 < p) (hpx : p + 11 = 4*x)
    (ha : 0 < a) (hb : 0 < b) (hc : Nat.Coprime a (3*b))
    (hd : 3*a*b ∣ x)
    (hm : (a % 11 = 1 ∧ b % 11 = 7) ∨ (a % 11 = 2 ∧ b % 11 = 3) ∨
      (a % 11 = 4 ∧ b % 11 = 6) ∨ (a % 11 = 8 ∧ b % 11 = 1)) :
    ∃ y z : ℕ, x < y ∧ y < z ∧
      4 / (p : ℚ) = 1 / (x : ℚ) + 1 / (y : ℚ) + 1 / (z : ℚ) := by
  have hprod : a*(3*b) ∣ p*x := by
    obtain ⟨m,hx⟩ := hd
    exact ⟨p*m,by rw [hx]; ring⟩
  apply eleven_of_unordered_split hp hp11 hpx ha (by positivity) hc hprod
  apply Nat.dvd_of_mod_eq_zero
  rcases hm with ⟨h,k⟩ | ⟨h,k⟩ | ⟨h,k⟩ | ⟨h,k⟩ <;>
    rw [Nat.add_mod, Nat.mul_mod 3 b 11, h, k]

/-- Products in the first two buckets of a three-way allocation. Each
list occurrence can be assigned to the left, to the right, or unused.
The input can be a list of residues, and repeated entries are retained. -/
def elevenAllocationProducts : List ℕ → List (ℕ × ℕ)
  | [] => [(1,1)]
  | a :: tail =>
      let pairs := elevenAllocationProducts tail
      pairs ++ pairs.map (fun (r,s) => (a*r,s)) ++ pairs.map (fun (r,s) => (r,a*s))

/-- The three exceptional residue lists cannot yield a two-bucket sum
that vanishes modulo 11, even if coprimality is not imposed. -/
theorem eleven_thin_allocations_no_sum {l : List ℕ} {r s : ℕ}
    (hl : l = [3,2,2] ∨ l = [3,6,6] ∨ l = [3,2,6])
    (hm : (r,s) ∈ elevenAllocationProducts l) : ¬ 11 ∣ r+s := by
  have ha : (elevenAllocationProducts l).all
      (fun (a,b) => decide (¬ 11 ∣ a+b)) = true := by
    rcases hl with h | h | h <;> subst l <;> decide
  have h := List.all_eq_true.mp ha (r,s) hm
  exact of_decide_eq_true h

/-- Assigning the entire first block to the left bucket and the second
block to the right realizes their products; the final block is unused. -/
theorem eleven_allocation_block_products (a b c : List ℕ) :
    (a.prod,b.prod) ∈ elevenAllocationProducts (a ++ b ++ c) := by
  have unused (l : List ℕ) : (1,1) ∈ elevenAllocationProducts l := by
    induction l with
    | nil => simp [elevenAllocationProducts]
    | cons x xs ih =>
      simp only [elevenAllocationProducts, List.mem_append]
      exact Or.inl (Or.inl ih)
  have rightBlock (l : List ℕ) :
      (1,l.prod) ∈ elevenAllocationProducts (l ++ c) := by
    induction l with
    | nil => simpa using unused c
    | cons x xs ih =>
      simp only [List.cons_append, List.prod_cons, elevenAllocationProducts, List.mem_append]
      exact Or.inr (List.mem_map.mpr ⟨(1,xs.prod),ih,rfl⟩)
  induction a with
  | nil => simpa using rightBlock b
  | cons x xs ih =>
    simp only [List.cons_append, List.prod_cons, elevenAllocationProducts, List.mem_append]
    exact Or.inl (Or.inr (List.mem_map.mpr ⟨(xs.prod,b.prod),ih,rfl⟩))

/-- Membership in the allocation enumeration is preserved by reordering
the factors, including repeated occurrences. -/
theorem eleven_allocation_perm {l m : List ℕ} (h : l.Perm m) :
    List.Perm (elevenAllocationProducts l) (elevenAllocationProducts m) := by
  induction h with
  | nil => rfl
  | cons a h ih =>
    exact (ih.append (ih.map _)).append (ih.map _)
  | swap a b l =>
    simp only [elevenAllocationProducts, List.map_append, List.map_map]
    have h₁ : (fun z : ℕ × ℕ => (a * (b * z.1),z.2)) =
        (fun z : ℕ × ℕ => (b * (a * z.1),z.2)) := by
      funext z
      rw [mul_left_comm a b]
    have h₂ : (fun z : ℕ × ℕ => (z.1,a * (b * z.2))) =
        (fun z : ℕ × ℕ => (z.1,b * (a * z.2))) := by
      funext z
      rw [mul_left_comm a b]
    simp only [Function.comp_def] at *
    rw [h₁, h₂]
    apply Multiset.coe_eq_coe.mp
    simp only [← Multiset.coe_add]
    letI : Std.Associative (fun u v : Multiset (ℕ × ℕ) => u + v) := ⟨Multiset.add_assoc⟩
    letI : Std.Commutative (fun u v : Multiset (ℕ × ℕ) => u + v) := ⟨Multiset.add_comm⟩
    ac_rfl
  | trans h₁ h₂ ih₁ ih₂ => exact ih₁.trans ih₂

/-- Any two factors whose product divides a positive number occur as
bucket products of its prime factors, with multiplicity. -/
theorem eleven_allocation_of_mul_dvd {r s n : ℕ} (hn : n ≠ 0)
    (h : r*s ∣ n) : (r,s) ∈ elevenAllocationProducts n.primeFactorsList := by
  obtain ⟨t, ht⟩ := h
  have hrs : r*s ≠ 0 := by intro hz; apply hn; simp [ht,hz]
  have hr : r ≠ 0 := fun hz => hrs (by simp [hz])
  have hs : s ≠ 0 := fun hz => hrs (by simp [hz])
  have htn : t ≠ 0 := by intro hz; apply hn; simp [ht,hz]
  have hp : List.Perm n.primeFactorsList (r.primeFactorsList ++ s.primeFactorsList ++ t.primeFactorsList) := by
    rw [ht]
    exact (Nat.perm_primeFactorsList_mul hrs htn).trans
      ((Nat.perm_primeFactorsList_mul hr hs).append_right _)
  apply (eleven_allocation_perm hp).mem_iff.mpr
  simpa only [Nat.prod_primeFactorsList hr,Nat.prod_primeFactorsList hs] using
    eleven_allocation_block_products r.primeFactorsList s.primeFactorsList t.primeFactorsList

/-- Reducing each factor modulo 11 and deleting occurrences of residue one
still represents each original allocation up to componentwise congruence. -/
theorem eleven_allocation_residue_reduce (l : List ℕ) {r s : ℕ}
    (h : (r,s) ∈ elevenAllocationProducts l) :
    ∃ a b, (a,b) ∈ elevenAllocationProducts ((l.map (· % 11)).filter (· != 1)) ∧
      a % 11 = r % 11 ∧ b % 11 = s % 11 := by
  induction l generalizing r s with
  | nil =>
    simp [elevenAllocationProducts] at h ⊢
    rcases h with ⟨rfl,rfl⟩
    exact ⟨rfl,rfl⟩
  | cons x xs ih =>
    let tail := (xs.map (· % 11)).filter (· != 1)
    have ht : (x % 11 :: xs.map (· % 11)).filter (· != 1) =
        if x % 11 = 1 then tail else x % 11 :: tail := by
      by_cases hx : x % 11 = 1 <;> simp [hx, tail, List.filter_cons]
    simp only [List.map_cons, ht]
    simp only [elevenAllocationProducts, List.mem_append] at h
    rcases h with (hm | hm) | hm
    · obtain ⟨a,b,hab,ha,hb⟩ := ih hm
      refine ⟨a,b,?_,ha,hb⟩
      split
      · exact hab
      · simp only [elevenAllocationProducts, List.mem_append]
        exact Or.inl (Or.inl hab)
    · obtain ⟨⟨u,v⟩,hu,he⟩ := List.mem_map.mp hm
      change (x*u,v) = (r,s) at he
      cases he
      obtain ⟨a,b,hab,ha,hb⟩ := ih hu
      split
      · rename_i hx
        refine ⟨a,b,hab,?_,hb⟩
        rw [Nat.mul_mod x u 11,hx,one_mul,Nat.mod_mod,ha]
      · refine ⟨(x % 11)*a,b,?_,?_,hb⟩
        · simp only [elevenAllocationProducts, List.mem_append]
          exact Or.inl (Or.inr (List.mem_map.mpr ⟨(a,b),hab,rfl⟩))
        · rw [Nat.mul_mod (x % 11) a 11,Nat.mod_mod,ha,← Nat.mul_mod x u 11]
    · obtain ⟨⟨u,v⟩,hu,he⟩ := List.mem_map.mp hm
      change (u,x*v) = (r,s) at he
      cases he
      obtain ⟨a,b,hab,ha,hb⟩ := ih hu
      split
      · rename_i hx
        refine ⟨a,b,hab,ha,?_⟩
        rw [Nat.mul_mod x v 11,hx,one_mul,Nat.mod_mod,hb]
      · refine ⟨a,(x % 11)*b,?_,ha,?_⟩
        · simp only [elevenAllocationProducts, List.mem_append]
          exact Or.inr (List.mem_map.mpr ⟨(a,b),hab,rfl⟩)
        · rw [Nat.mul_mod (x % 11) b 11,Nat.mod_mod,hb,← Nat.mul_mod x v 11]

/-- The thin residue obstructions transfer to actual divisor pairs,
without requiring the prime factors to be listed in a particular order. -/
theorem eleven_thin_divisor_pair_no_sum {n r s : ℕ} {l : List ℕ}
    (hn : n ≠ 0) (hdiv : r*s ∣ n)
    (hp : ((n.primeFactorsList.map (· % 11)).filter (· != 1)).Perm l)
    (hl : l = [3,2,2] ∨ l = [3,6,6] ∨ l = [3,2,6]) :
    ¬ 11 ∣ r+s := by
  obtain ⟨a,b,hm,ha,hb⟩ :=
    eleven_allocation_residue_reduce n.primeFactorsList (eleven_allocation_of_mul_dvd hn hdiv)
  have hmem := (eleven_allocation_perm hp).mem_iff.mp hm
  intro hs
  apply eleven_thin_allocations_no_sum hl hmem
  apply Nat.dvd_iff_mod_eq_zero.mpr
  rw [Nat.add_mod a b 11,ha,hb,← Nat.add_mod r s 11]
  exact Nat.dvd_iff_mod_eq_zero.mp hs

/-- The product of the reduced factors, omitting residue one, still
represents the original product modulo 11. -/
theorem eleven_filtered_prod_mod (l : List ℕ) :
    (((l.map (· % 11)).filter (· != 1)).prod) % 11 = l.prod % 11 := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    by_cases hx : x % 11 = 1
    · simp only [List.map_cons, List.filter_cons, hx, bne_self_eq_false,
        Bool.false_eq_true, if_false, List.prod_cons]
      rw [ih, Nat.mul_mod x xs.prod 11, hx, one_mul, Nat.mod_mod]
    · have htest : (x % 11 != 1) = true := by simpa using hx
      simp only [List.map_cons, List.filter_cons, htest, if_true, List.prod_cons]
      rw [Nat.mul_mod (x % 11) _ 11, Nat.mod_mod, ih, ← Nat.mul_mod x xs.prod 11]

/-- The mixed thin pattern of the proposed first denominator excludes
every divisor pair of the full product p*x whose sum is divisible by 11. -/
theorem eleven_mixed_thin_full_product_no_sum {p x r s : ℕ}
    (hp : p.Prime) (hx : x ≠ 0) (hpx : p + 11 = 4*x)
    (hl : ((x.primeFactorsList.map (· % 11)).filter (· != 1)).Perm [3,2,6])
    (hd : r*s ∣ p*x) : ¬ 11 ∣ r+s := by
  have hmod := eleven_filtered_prod_mod x.primeFactorsList
  rw [hl.prod_eq, Nat.prod_primeFactorsList hx] at hmod
  have hxmod : x % 11 = 3 := hmod.symm
  have hpmod := congrArg (fun k : ℕ => k % 11) hpx
  change (p + 11) % 11 = (4*x) % 11 at hpmod
  rw [Nat.add_mod_right, Nat.mul_mod 4 x 11, hxmod] at hpmod
  have hpone : p % 11 = 1 := hpmod
  have hm := Nat.perm_primeFactorsList_mul hp.ne_zero hx
  rw [Nat.primeFactorsList_prime hp, List.singleton_append] at hm
  have hf := (hm.map (· % 11)).filter (· != 1)
  simp [hpone, List.filter_cons] at hf
  exact eleven_thin_divisor_pair_no_sum (mul_ne_zero hp.ne_zero hx) hd
    (hf.trans hl) (Or.inr (Or.inr rfl))

/-- For the mixed thin pattern, choosing x first cannot give an
ordered completion. This places no restriction on other first denominators. -/
theorem fixed_first_eleven_mixed_thin_no_completion {p x : ℕ}
    (hp : p.Prime) (hp11 : 11 < p) (hpx : p + 11 = 4*x)
    (hl : ((x.primeFactorsList.map (· % 11)).filter (· != 1)).Perm [3,2,6]) :
    ¬ (∃ y z : ℕ, x < y ∧ y < z ∧
      4 / (p : ℚ) = 1 / (x : ℚ) + 1 / (y : ℚ) + 1 / (z : ℚ)) := by
  intro h
  obtain ⟨r,s,hr,hrs,_,hd,hs⟩ := (eleven_split hp hp11 hpx).mp h
  have hr' : (r.toNat : ℤ) = r := Int.toNat_of_nonneg (by omega)
  have hs' : (s.toNat : ℤ) = s := Int.toNat_of_nonneg (by omega)
  have hd' : r.toNat * s.toNat ∣ p*x := by
    exact_mod_cast (show (r.toNat : ℤ) * (s.toNat : ℤ) ∣ (p : ℤ)*(x : ℤ) by
      simpa only [hr',hs'] using hd)
  have hsum : 11 ∣ r.toNat + s.toNat := by
    exact_mod_cast (show (11 : ℤ) ∣ (r.toNat : ℤ) + (s.toNat : ℤ) by
      simpa only [hr',hs'] using hs)
  exact eleven_mixed_thin_full_product_no_sum hp (by omega) hpx hl hd' hsum

/-- Each residue in the filtered list comes from an actual prime divisor. -/
private theorem eleven_prime_of_filtered_mem {x k : ℕ}
    (h : k ∈ (x.primeFactorsList.map (· % 11)).filter (· != 1)) :
    ∃ a : ℕ, a.Prime ∧ a ∣ x ∧ a % 11 = k := by
  obtain ⟨a, ha, hak⟩ := List.mem_map.mp (List.mem_filter.mp h).1
  exact ⟨a, Nat.prime_of_mem_primeFactorsList ha,
    Nat.dvd_of_mem_primeFactorsList ha, hak⟩

/-- The two homogeneous thin patterns admit a completion when
`x = (p+11)/4`. The case with repeated residue 2 uses the split
`(p*q,a)`; the case with repeated residue 6 uses `(1,p*a*q)`. -/
theorem fixed_first_eleven_homogeneous_thin_completion {p x : ℕ}
    (hp : p.Prime) (hp11 : 11 < p) (hpx : p + 11 = 4*x)
    (hl : ((x.primeFactorsList.map (· % 11)).filter (· != 1)).Perm [3,2,2] ∨
      ((x.primeFactorsList.map (· % 11)).filter (· != 1)).Perm [3,6,6]) :
    ∃ y z : ℕ, x < y ∧ y < z ∧
      4 / (p : ℚ) = 1 / (x : ℚ) + 1 / (y : ℚ) + 1 / (z : ℚ) := by
  have hx : x ≠ 0 := by omega
  have hxp : x < p := by omega
  have t := eleven_filtered_prod_mod x.primeFactorsList
  have t' := congrArg (fun k : ℕ => k % 11) hpx
  change (p + 11) % 11 = (4*x) % 11 at t'
  have hthree : 3 ∈ (x.primeFactorsList.map (· % 11)).filter (· != 1) := by
    rcases hl with h | h <;> exact h.mem_iff.mpr (by decide)
  obtain ⟨a, ha, hax, har⟩ := eleven_prime_of_filtered_mem hthree
  rcases hl with h | h
  · obtain ⟨q,hq,hqx,hqr⟩ := eleven_prime_of_filtered_mem (h.mem_iff.mpr (by decide : 2 ∈ [3,2,2]))
    have hmod : x % 11 = 1 := by
      rw [h.prod_eq, Nat.prod_primeFactorsList hx] at t
      exact t.symm
    rw [Nat.add_mod_right, Nat.mul_mod 4 x 11, hmod] at t'
    have hpmod : p % 11 = 4 := t'
    have caq : Nat.Coprime a q := (Nat.coprime_primes ha hq).mpr (by
      intro e
      subst q
      omega)
    have cap : Nat.Coprime a p := (Nat.coprime_primes ha hp).mpr
      (ne_of_lt ((Nat.le_of_dvd (Nat.pos_of_ne_zero hx) hax).trans_lt hxp))
    obtain ⟨m,hm⟩ := caq.mul_dvd_of_dvd_of_dvd hax hqx
    apply eleven_of_unordered_split (r := p*q) (s := a) hp hp11 hpx
      (Nat.mul_pos hp.pos hq.pos) ha.pos
      ((Nat.coprime_mul_iff_right.mpr ⟨cap,caq⟩).symm) ⟨m, by rw [hm]; ring⟩
    apply Nat.dvd_of_mod_eq_zero
    rw [Nat.add_mod, Nat.mul_mod p q 11, hpmod, hqr, har]
  · obtain ⟨q,hq,hqx,hqr⟩ := eleven_prime_of_filtered_mem (h.mem_iff.mpr (by decide : 6 ∈ [3,6,6]))
    have hmod : x % 11 = 9 := by
      rw [h.prod_eq, Nat.prod_primeFactorsList hx] at t
      exact t.symm
    rw [Nat.add_mod_right, Nat.mul_mod 4 x 11, hmod] at t'
    have hpmod : p % 11 = 3 := t'
    have caq : Nat.Coprime a q := (Nat.coprime_primes ha hq).mpr (by
      intro e
      subst q
      omega)
    obtain ⟨m,hm⟩ := caq.mul_dvd_of_dvd_of_dvd hax hqx
    apply eleven_of_unordered_split (r := 1) (s := p*a*q) hp hp11 hpx
      (by decide) (Nat.mul_pos (Nat.mul_pos hp.pos ha.pos) hq.pos)
      (Nat.coprime_one_left _) ⟨m, by rw [hm]; ring⟩
    apply Nat.dvd_of_mod_eq_zero
    rw [Nat.add_mod, Nat.mul_mod (p*a) q 11, Nat.mul_mod p a 11, hpmod, har, hqr]

/-- On these three thin patterns, the third candidate fails exactly when
the two primitive residues are mixed rather than equal. -/
theorem fixed_first_eleven_thin_completion_iff {p x : ℕ}
    (hp : p.Prime) (hp11 : 11 < p) (hpx : p + 11 = 4*x)
    (hl : ((x.primeFactorsList.map (· % 11)).filter (· != 1)).Perm [3,2,2] ∨
      ((x.primeFactorsList.map (· % 11)).filter (· != 1)).Perm [3,6,6] ∨
      ((x.primeFactorsList.map (· % 11)).filter (· != 1)).Perm [3,2,6]) :
    (∃ y z : ℕ, x < y ∧ y < z ∧
      4 / (p : ℚ) = 1 / (x : ℚ) + 1 / (y : ℚ) + 1 / (z : ℚ)) ↔
      ¬ ((x.primeFactorsList.map (· % 11)).filter (· != 1)).Perm [3,2,6] := by
  constructor
  · intro h hm
    exact fixed_first_eleven_mixed_thin_no_completion hp hp11 hpx hm h
  · intro hm
    rcases hl with h | h | h
    · exact fixed_first_eleven_homogeneous_thin_completion hp hp11 hpx (Or.inl h)
    · exact fixed_first_eleven_homogeneous_thin_completion hp hp11 hpx (Or.inr h)
    · exact (hm h).elim

/-- If the proposed first denominator has only the nonunit residues
`[3,2]` or `[3,6]` modulo 11, the additional prime factor `p` supplies
a second copy of 2 or 6, respectively. Neither full product admits
a divisor pair with sum divisible by 11. -/
theorem eleven_short_thin_full_product_no_sum {p x r s : ℕ}
    (hp : p.Prime) (hx : x ≠ 0) (hpx : p + 11 = 4*x)
    (hl : ((x.primeFactorsList.map (· % 11)).filter (· != 1)).Perm [3,2] ∨
      ((x.primeFactorsList.map (· % 11)).filter (· != 1)).Perm [3,6])
    (hd : r*s ∣ p*x) : ¬ 11 ∣ r+s := by
  have hmod := eleven_filtered_prod_mod x.primeFactorsList
  have hpmod := congrArg (fun k : ℕ => k % 11) hpx
  change (p + 11) % 11 = (4*x) % 11 at hpmod
  have hm := Nat.perm_primeFactorsList_mul hp.ne_zero hx
  rw [Nat.primeFactorsList_prime hp, List.singleton_append] at hm
  have hf := (hm.map (· % 11)).filter (· != 1)
  rcases hl with hl | hl
  · rw [hl.prod_eq, Nat.prod_primeFactorsList hx] at hmod
    have hxmod : x % 11 = 6 := hmod.symm
    rw [Nat.add_mod_right, Nat.mul_mod 4 x 11, hxmod] at hpmod
    have hpmod' : p % 11 = 2 := hpmod
    simp [hpmod', List.filter_cons] at hf
    have hswap : ([2,3,2] : List ℕ).Perm [3,2,2] := List.Perm.swap 3 2 [2]
    exact eleven_thin_divisor_pair_no_sum (mul_ne_zero hp.ne_zero hx) hd
      ((hf.trans (hl.cons 2)).trans hswap) (Or.inl rfl)
  · rw [hl.prod_eq, Nat.prod_primeFactorsList hx] at hmod
    have hxmod : x % 11 = 7 := hmod.symm
    rw [Nat.add_mod_right, Nat.mul_mod 4 x 11, hxmod] at hpmod
    have hpmod' : p % 11 = 6 := hpmod
    simp [hpmod', List.filter_cons] at hf
    have hswap : ([6,3,6] : List ℕ).Perm [3,6,6] := List.Perm.swap 3 6 [6]
    exact eleven_thin_divisor_pair_no_sum (mul_ne_zero hp.ne_zero hx) hd
      ((hf.trans (hl.cons 6)).trans hswap) (Or.inr (Or.inl rfl))

/-- The two short thin patterns rule out the fixed first choice
`x = (p+11)/4`, but do not rule out other first denominators. -/
theorem fixed_first_eleven_short_thin_no_completion {p x : ℕ}
    (hp : p.Prime) (hp11 : 11 < p) (hpx : p + 11 = 4*x)
    (hl : ((x.primeFactorsList.map (· % 11)).filter (· != 1)).Perm [3,2] ∨
      ((x.primeFactorsList.map (· % 11)).filter (· != 1)).Perm [3,6]) :
    ¬ (∃ y z : ℕ, x < y ∧ y < z ∧
      4 / (p : ℚ) = 1 / (x : ℚ) + 1 / (y : ℚ) + 1 / (z : ℚ)) := by
  intro h
  obtain ⟨r,s,hr,hrs,_,hd,hs⟩ := (eleven_split hp hp11 hpx).mp h
  have hr' : (r.toNat : ℤ) = r := Int.toNat_of_nonneg (by omega)
  have hs' : (s.toNat : ℤ) = s := Int.toNat_of_nonneg (by omega)
  have hd' : r.toNat * s.toNat ∣ p*x := by
    exact_mod_cast (show (r.toNat : ℤ) * (s.toNat : ℤ) ∣ (p : ℤ)*(x : ℤ) by
      simpa only [hr',hs'] using hd)
  have hsum : 11 ∣ r.toNat + s.toNat := by
    exact_mod_cast (show (11 : ℤ) ∣ (r.toNat : ℤ) + (s.toNat : ℤ) by
      simpa only [hr',hs'] using hs)
  exact eleven_short_thin_full_product_no_sum hp (by omega) hpx hl hd' hsum

/-- The sorted short residue patterns for which no allocation can have
sum divisible by 11 after adding the residue of (p = 4x-11). -/
def elevenShortObstructions : List (List ℕ) :=
  [[], [2], [3], [4], [5], [6], [7], [9],
   [2,3], [2,6], [2,7], [3,3], [3,4], [3,5], [3,6], [3,9],
   [4,4], [4,5], [4,9], [5,5], [5,7], [5,9], [6,6], [7,7], [9,9]]

/-- Check the finite obstruction list by kernel reduction. An occurrence
is assigned to the left divisor, right divisor, or neither. -/
theorem eleven_short_obstructions_table :
    ∀ l ∈ elevenShortObstructions,
      ∀ q ∈ elevenAllocationProducts
        ((if (4*l.prod) % 11 = 1 then [] else [(4*l.prod) % 11]) ++ l),
        (q.1 + q.2) % 11 ≠ 0 := by
  intro l hl q hq
  have ht : elevenShortObstructions.all (fun v =>
    (elevenAllocationProducts
      ((if (4*v.prod) % 11 = 1 then [] else [(4*v.prod) % 11]) ++ v)).all
        (fun z => decide ((z.1 + z.2) % 11 ≠ 0))) = true := by decide
  exact of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp ht l hl) q hq)

/-- Transfer the short table to actual divisors, independently of prime
factor order and allowing repeated factors. -/
theorem eleven_short_divisor_pair_no_sum {p x r s : ℕ} {l : List ℕ}
    (hp : p.Prime) (hx : x ≠ 0) (hpx : p + 11 = 4*x)
    (hl : ((x.primeFactorsList.map (· % 11)).filter (· != 1)).Perm l)
    (ht : l ∈ elevenShortObstructions) (hd : r*s ∣ p*x) :
    ¬ 11 ∣ r+s := by
  have hxmod := eleven_filtered_prod_mod x.primeFactorsList
  rw [hl.prod_eq, Nat.prod_primeFactorsList hx] at hxmod
  have hpmod := congrArg (fun k : ℕ => k % 11) hpx
  change (p + 11) % 11 = (4*x) % 11 at hpmod
  rw [Nat.add_mod_right, Nat.mul_mod 4 x 11, ← hxmod, ← Nat.mul_mod 4 l.prod 11] at hpmod
  have hm := Nat.perm_primeFactorsList_mul hp.ne_zero hx
  rw [Nat.primeFactorsList_prime hp, List.singleton_append] at hm
  have hf := (hm.map (· % 11)).filter (· != 1)
  have hlist : (((p*x).primeFactorsList.map (· % 11)).filter (· != 1)).Perm
      ((if (4*l.prod) % 11 = 1 then [] else [(4*l.prod) % 11]) ++ l) := by
    by_cases h : p % 11 = 1
    · have h' : (4*l.prod) % 11 = 1 := hpmod.symm.trans h
      have hf' : (((p*x).primeFactorsList.map (· % 11)).filter (· != 1)).Perm
          ((x.primeFactorsList.map (· % 11)).filter (· != 1)) := by
        simpa [List.filter_cons, h] using hf
      simpa [h'] using hf'.trans hl
    · have h' : (4*l.prod) % 11 ≠ 1 := fun hh => h (hpmod.trans hh)
      have hf' : (((p*x).primeFactorsList.map (· % 11)).filter (· != 1)).Perm
          (p % 11 :: (x.primeFactorsList.map (· % 11)).filter (· != 1)) := by
        simpa [List.filter_cons, h] using hf
      simpa [← hpmod, h] using hf'.trans (hl.cons (p % 11))
  obtain ⟨a,b,ha,har,hbs⟩ := eleven_allocation_residue_reduce _
    (eleven_allocation_of_mul_dvd (mul_ne_zero hp.ne_zero hx) hd)
  have ht' := eleven_short_obstructions_table l ht (a,b)
    ((eleven_allocation_perm hlist).mem_iff.mp ha)
  intro hs
  apply ht'
  change (a+b) % 11 = 0
  rw [Nat.add_mod a b 11, har, hbs, ← Nat.add_mod r s 11]
  exact Nat.dvd_iff_mod_eq_zero.mp hs

/-- The obstruction table rules out one fixed first denominator only. -/
theorem fixed_first_eleven_short_no_completion {p x : ℕ} {l : List ℕ}
    (hp : p.Prime) (hp11 : 11 < p) (hpx : p + 11 = 4*x)
    (hl : ((x.primeFactorsList.map (· % 11)).filter (· != 1)).Perm l)
    (ht : l ∈ elevenShortObstructions) :
    ¬ (∃ y z : ℕ, x < y ∧ y < z ∧
      4 / (p : ℚ) = 1 / (x : ℚ) + 1 / (y : ℚ) + 1 / (z : ℚ)) := by
  intro h
  obtain ⟨r,s,hr,hrs,_,hd,hs⟩ := (eleven_split hp hp11 hpx).mp h
  have hr' : (r.toNat : ℤ) = r := Int.toNat_of_nonneg (by omega)
  have hs' : (s.toNat : ℤ) = s := Int.toNat_of_nonneg (by omega)
  have hd' : r.toNat * s.toNat ∣ p*x := by
    exact_mod_cast (show (r.toNat : ℤ) * (s.toNat : ℤ) ∣ (p : ℤ)*(x : ℤ) by
      simpa only [hr',hs'] using hd)
  have hsum : 11 ∣ r.toNat + s.toNat := by
    exact_mod_cast (show (11 : ℤ) ∣ (r.toNat : ℤ) + (s.toNat : ℤ) by
      simpa only [hr',hs'] using hs)
  exact eleven_short_divisor_pair_no_sum hp (by omega) hpx hl ht hd' hsum

/-- At the third first-denominator candidate, a positive divisor pair
with a vanishing sum modulo 11 still gives a completion if it is not
coprime: divide both entries by their gcd, a unit modulo 11. -/
theorem fixed_first_eleven_of_divisor_pair {p x r s : ℕ} (hp : p.Prime)
    (hp11 : 11 < p) (hpx : p + 11 = 4*x)
    (hr : 0 < r) (hs : 0 < s) (hd : r*s ∣ p*x) (hm : 11 ∣ r+s) :
    ∃ y z : ℕ, x < y ∧ y < z ∧
      4 / (p : ℚ) = 1 / (x : ℚ) + 1 / (y : ℚ) + 1 / (z : ℚ) := by
  have hprime : Nat.Prime 11 := by decide
  have hnp : ¬ 11 ∣ p := fun hh =>
    (Nat.ne_of_lt hp11) ((Nat.prime_dvd_prime_iff_eq hprime hp).mp hh)
  have hnx : ¬ 11 ∣ x := by
    intro hh
    obtain ⟨k,hk⟩ := hh
    apply hnp
    exact ⟨4*k-1, by omega⟩
  have hnr : ¬ 11 ∣ r := fun hh =>
    (hprime.dvd_mul.mp (hh.trans ((Nat.dvd_mul_right r s).trans hd))).elim hnp hnx
  let g := r.gcd s
  have hg : 0 < g := Nat.gcd_pos_of_pos_left s hr
  have hgr : g ∣ r := Nat.gcd_dvd_left r s
  have hgs : g ∣ s := Nat.gcd_dvd_right r s
  have ec : Nat.Coprime 11 g := hprime.coprime_iff_not_dvd.mpr
    (fun hh => hnr (hh.trans hgr))
  have er : r / g * g = r := Nat.div_mul_cancel hgr
  have es : s / g * g = s := Nat.div_mul_cancel hgs
  apply eleven_of_unordered_split hp hp11 hpx
    (Nat.div_pos (Nat.le_of_dvd hr hgr) hg) (Nat.div_pos (Nat.le_of_dvd hs hgs) hg)
    (Nat.coprime_div_gcd_div_gcd hg)
  · exact (Nat.mul_dvd_mul (Nat.div_dvd_of_dvd hgr) (Nat.div_dvd_of_dvd hgs)).trans hd
  · apply ec.dvd_of_dvd_mul_right
    rwa [Nat.add_mul, er, es]

/-- Raw positive divisor-pair witnesses are sufficient and necessary
for a completion at the third first-denominator candidate. -/
theorem fixed_first_eleven_divisor_pair_iff {p x : ℕ} (hp : p.Prime)
    (hp11 : 11 < p) (hpx : p + 11 = 4*x) :
    (∃ y z : ℕ, x < y ∧ y < z ∧
      4 / (p : ℚ) = 1 / (x : ℚ) + 1 / (y : ℚ) + 1 / (z : ℚ)) ↔
    ∃ r s : ℕ, 0 < r ∧ 0 < s ∧ r*s ∣ p*x ∧ 11 ∣ r+s := by
  constructor
  · intro h
    obtain ⟨r,s,hr,hrs,_,hd,hs⟩ := (eleven_split hp hp11 hpx).mp h
    have er : (r.toNat : ℤ) = r := Int.toNat_of_nonneg (by omega)
    have es : (s.toNat : ℤ) = s := Int.toNat_of_nonneg (by omega)
    refine ⟨r.toNat,s.toNat,by omega,by omega,?_,?_⟩
    · exact_mod_cast (show (r.toNat : ℤ) * (s.toNat : ℤ) ∣ (p : ℤ)*(x : ℤ)
        by simpa only [er,es] using hd)
    · exact_mod_cast (show (11 : ℤ) ∣ (r.toNat : ℤ) + (s.toNat : ℤ)
        by simpa only [er,es] using hs)
  · rintro ⟨r,s,hr,hs,hd,hm⟩
    exact fixed_first_eleven_of_divisor_pair hp hp11 hpx hr hs hd hm

/-- Three selected factor occurrences of residues 2 or 6, in order by residue,
give a completion when their product divides the quotient by a reserved 3. -/
theorem fixed_first_eleven_of_reserved_three_triple {p x u v w : ℕ}
    (hp : p.Prime) (hp11 : 11 < p) (hpx : p + 11 = 4*x)
    (hu : 0 < u) (hv : 0 < v) (hw : 0 < w)
    (hd : 3*(u*v*w) ∣ x)
    (hres : (u%11,v%11,w%11) = (2,2,2) ∨ (u%11,v%11,w%11) = (2,2,6) ∨
      (u%11,v%11,w%11) = (2,6,6) ∨ (u%11,v%11,w%11) = (6,6,6)) :
    ∃ y z : ℕ, x < y ∧ y < z ∧
      4 / (p : ℚ) = 1 / (x : ℚ) + 1 / (y : ℚ) + 1 / (z : ℚ) := by
  have close {r s : ℕ} (hr : 0 < r) (hs : 0 < s)
      (he : r*s = 3*(u*v*w)) (hz : (r+s)%11 = 0) :
      ∃ y z : ℕ, x < y ∧ y < z ∧
        4 / (p : ℚ) = 1 / (x : ℚ) + 1 / (y : ℚ) + 1 / (z : ℚ) := by
    apply fixed_first_eleven_of_divisor_pair hp hp11 hpx hr hs _ (Nat.dvd_of_mod_eq_zero hz)
    rw [he]
    exact hd.trans (Nat.dvd_mul_left x p)
  have mm {a b c d : ℕ} (ha : a%11 = c%11) (hb : b%11 = d%11) :
      (a*b)%11 = (c*d)%11 := by
    rw [Nat.mul_mod a b 11, Nat.mul_mod c d 11, ha, hb]
  have ma {a b c d : ℕ} (ha : a%11 = c%11) (hb : b%11 = d%11) :
      (a+b)%11 = (c+d)%11 := by
    rw [Nat.add_mod a b 11, Nat.add_mod c d 11, ha, hb]
  rcases hres with h | h | h | h
  all_goals
    simp only [Prod.mk.injEq] at h
    obtain ⟨eu,ev,ew⟩ := h
  · apply close (r := u*v*w) (s := 3) (by positivity) (by decide) (by ac_rfl)
    exact (ma (mm (mm (c := 2) (d := 2) eu ev) (d := 2) ew) (d := 3) rfl).trans (by decide)
  · apply close (r := u*v) (s := 3*w) (by positivity) (by positivity) (by ac_rfl)
    exact (ma (mm (c := 2) (d := 2) eu ev) (mm (c := 3) (d := 6) rfl ew)).trans (by decide)
  · apply close (r := u) (s := 3*v*w) hu (by positivity) (by ac_rfl)
    exact (ma (c := 2) eu (mm (mm (c := 3) (d := 6) rfl ev) (d := 6) ew)).trans (by decide)
  · apply close (r := 1) (s := 3*u*v*w) (by decide) (by positivity) (by ac_rfl)
    exact (ma (c := 1) rfl (mm (mm (mm (c := 3) (d := 6) rfl eu) (d := 6) ev) (d := 6) ew)).trans (by decide)

/-- Selecting a subpermutation, rather than membership of three values,
preserves prime multiplicities when passing to a divisor of the quotient. -/
theorem fixed_first_eleven_of_quotient_factor_triple {p x u v w : ℕ}
    (hp : p.Prime) (hp11 : 11 < p) (hpx : p + 11 = 4*x)
    (h3 : 3 ∣ x) (hsub : List.Subperm [u,v,w] (x/3).primeFactorsList)
    (hres : (u%11,v%11,w%11) = (2,2,2) ∨ (u%11,v%11,w%11) = (2,2,6) ∨
      (u%11,v%11,w%11) = (2,6,6) ∨ (u%11,v%11,w%11) = (6,6,6)) :
    ∃ y z : ℕ, x < y ∧ y < z ∧
      4 / (p : ℚ) = 1 / (x : ℚ) + 1 / (y : ℚ) + 1 / (z : ℚ) := by
  obtain ⟨l,hperm,hlist⟩ := List.subperm_iff.mp hsub
  have hmem (a : ℕ) (ha : a ∈ [u,v,w]) : 0 < a :=
    (Nat.prime_of_mem_primeFactorsList (hperm.mem_iff.mp (hlist.subset ha))).pos
  have hq : x/3 ≠ 0 := by omega
  have hd := hlist.prod_dvd_prod
  rw [hperm.prod_eq, Nat.prod_primeFactorsList hq] at hd
  have hd' : u*v*w ∣ x/3 := by simpa [mul_assoc] using hd
  have hmul := Nat.mul_dvd_mul_left 3 hd'
  rw [Nat.mul_comm 3 (x/3), Nat.div_mul_cancel h3] at hmul
  exact fixed_first_eleven_of_reserved_three_triple hp hp11 hpx
    (hmem _ (by simp)) (hmem _ (by simp)) (hmem _ (by simp)) hmul hres

private theorem eleven_lift_residue_subperm {a b : List ℕ}
    (h : List.Subperm a (b.map (· % 11))) :
    ∃ l : List ℕ, List.Subperm l b ∧ a = l.map (· % 11) := by
  obtain ⟨r, hperm, hsub⟩ := h
  obtain ⟨l, hl, hr⟩ := List.sublist_map_iff.mp hsub
  have h' : a.Perm (l.map (· % 11)) := hr ▸ hperm.symm
  have comp := congrFun (congrFun (List.eq_map_comp_perm (fun k : ℕ => k % 11)).symm a) l
  obtain ⟨t, ht, htl⟩ := comp ▸ h'
  exact ⟨t, htl.subperm.trans hl.subperm, ht⟩

/-- Three quotient residues suffice, counting occurrences even when equal. -/
theorem fixed_first_eleven_of_quotient_residue_triple {p x a b c : ℕ}
    (hp : p.Prime) (hp11 : 11 < p) (hpx : p + 11 = 4*x)
    (h3 : 3 ∣ x) (hsub : List.Subperm [a,b,c] ((x/3).primeFactorsList.map (· % 11)))
    (hres : (a,b,c) = (2,2,2) ∨ (a,b,c) = (2,2,6) ∨
      (a,b,c) = (2,6,6) ∨ (a,b,c) = (6,6,6)) :
    ∃ y z : ℕ, x < y ∧ y < z ∧
      4 / (p : ℚ) = 1 / (x : ℚ) + 1 / (y : ℚ) + 1 / (z : ℚ) := by
  obtain ⟨l, hl, hmap⟩ := eleven_lift_residue_subperm hsub
  rcases l with _ | ⟨u, _ | ⟨v, _ | ⟨w, _ | ⟨q,l⟩⟩⟩⟩ <;>
    simp only [List.map, List.cons.injEq, List.cons_ne_nil,
      and_false, and_true] at hmap
  · obtain ⟨ha,hb,hc⟩ := hmap
    exact fixed_first_eleven_of_quotient_factor_triple hp hp11 hpx h3 hl
      (by simpa only [← ha, ← hb, ← hc] using hres)
  · obtain ⟨_,_,_,hn⟩ := hmap
    cases hn


/-- A square residue other than 1 paired with residue 2 or 6 completes the
fixed first denominator when their product divides the quotient by a reserved 3. -/
theorem fixed_first_eleven_of_reserved_three_mixed_pair {p x a q : ℕ}
    (hp : p.Prime) (hp11 : 11 < p) (hpx : p + 11 = 4*x)
    (hd : 3*(a*q) ∣ x)
    (ha : a%11 = 3 ∨ a%11 = 4 ∨ a%11 = 5 ∨ a%11 = 9)
    (hq : q%11 = 2 ∨ q%11 = 6) :
    ∃ y z : ℕ, x < y ∧ y < z ∧
      4 / (p : ℚ) = 1 / (x : ℚ) + 1 / (y : ℚ) + 1 / (z : ℚ) := by
  have ha0 : 0 < a := by omega
  have hq0 : 0 < q := by omega
  have close {r s : ℕ} (hr : 0 < r) (hs : 0 < s)
      (he : r*s ∣ 3*(a*q)) (hz : (r+s)%11 = 0) :
      ∃ y z : ℕ, x < y ∧ y < z ∧
        4 / (p : ℚ) = 1 / (x : ℚ) + 1 / (y : ℚ) + 1 / (z : ℚ) :=
    fixed_first_eleven_of_divisor_pair hp hp11 hpx hr hs
      (he.trans (hd.trans (Nat.dvd_mul_left x p))) (Nat.dvd_of_mod_eq_zero hz)
  have mm {a b c d : ℕ} (ha : a%11 = c%11) (hb : b%11 = d%11) :
      (a*b)%11 = (c*d)%11 := by
    rw [Nat.mul_mod a b 11, Nat.mul_mod c d 11, ha, hb]
  have ma {a b c d : ℕ} (ha : a%11 = c%11) (hb : b%11 = d%11) :
      (a+b)%11 = (c+d)%11 := by
    rw [Nat.add_mod a b 11, Nat.add_mod c d 11, ha, hb]
  rcases ha with h3 | h4 | h5 | h9 <;> rcases hq with h2 | h6
  · apply close (r := q) (s := 3*a) hq0 (by positivity) (by rw [show q*(3*a) = 3*(a*q) by ac_rfl])
    exact (ma (c := 2) h2 (mm (c := 3) (d := 3) rfl h3)).trans (by decide)
  · apply close (r := 1) (s := 3*(a*q)) (by decide) (by positivity) (by simp)
    exact (ma (c := 1) rfl (mm (c := 3) rfl (mm (c := 3) (d := 6) h3 h6))).trans (by decide)
  · apply close (r := 3) (s := a*q) (by decide) (by positivity) dvd_rfl
    exact (ma (c := 3) rfl (mm (c := 4) (d := 2) h4 h2)).trans (by decide)
  · apply close (r := a) (s := 3*q) ha0 (by positivity) (by rw [show a*(3*q) = 3*(a*q) by ac_rfl])
    exact (ma (c := 4) h4 (mm (c := 3) (d := 6) rfl h6)).trans (by decide)
  · apply close (r := 1) (s := a*q) (by decide) (by positivity)
    · simp
    · exact (ma (c := 1) rfl (mm (c := 5) (d := 2) h5 h2)).trans (by decide)
  · apply close (r := q) (s := a) hq0 ha0
    · rw [Nat.mul_comm q a]
      exact Nat.dvd_mul_left (a*q) 3
    · exact (ma (c := 6) (d := 5) h6 h5).trans (by decide)
  · apply close (r := q) (s := a) hq0 ha0
    · rw [Nat.mul_comm q a]
      exact Nat.dvd_mul_left (a*q) 3
    · exact (ma (c := 2) (d := 9) h2 h9).trans (by decide)
  · apply close (r := 1) (s := a*q) (by decide) (by positivity)
    · simp
    · exact (ma (c := 1) rfl (mm (c := 9) (d := 6) h9 h6)).trans (by decide)

/-- The mixed-pair rule lifts from two residue occurrences, preserving
multiplicities in the quotient factor list. -/
theorem fixed_first_eleven_of_quotient_residue_mixed_pair {p x A Q : ℕ}
    (hp : p.Prime) (hp11 : 11 < p) (hpx : p + 11 = 4*x) (h3 : 3 ∣ x)
    (hsub : List.Subperm [A,Q] ((x/3).primeFactorsList.map (· % 11)))
    (ha : A = 3 ∨ A = 4 ∨ A = 5 ∨ A = 9) (hq : Q = 2 ∨ Q = 6) :
    ∃ y z : ℕ, x < y ∧ y < z ∧
      4 / (p : ℚ) = 1 / (x : ℚ) + 1 / (y : ℚ) + 1 / (z : ℚ) := by
  obtain ⟨l, hl, hmap⟩ := eleven_lift_residue_subperm hsub
  rcases l with _ | ⟨a, _ | ⟨q, _ | ⟨v,l⟩⟩⟩ <;>
    simp only [List.map, List.cons.injEq, List.cons_ne_nil,
      and_false, and_true] at hmap
  · obtain ⟨ea,eq⟩ := hmap
    obtain ⟨l,hperm,hlist⟩ := List.subperm_iff.mp hl
    have hn : x/3 ≠ 0 := by omega
    have hd := hlist.prod_dvd_prod
    rw [hperm.prod_eq, Nat.prod_primeFactorsList hn] at hd
    have hd' : a*q ∣ x/3 := by simpa using hd
    have hmul := Nat.mul_dvd_mul_left 3 hd'
    rw [Nat.mul_comm 3 (x/3), Nat.div_mul_cancel h3] at hmul
    exact fixed_first_eleven_of_reserved_three_mixed_pair hp hp11 hpx hmul
      (by simpa only [← ea] using ha) (by simpa only [← eq] using hq)
  · obtain ⟨_,_,hn⟩ := hmap
    cases hn


/-- Removing residue 1 preserves the occurrence of the reserved factor 3.
The remaining list records the factors of the quotient, with multiplicity. -/
theorem eleven_filtered_factor_residues_perm {x : ℕ}
    (hx : x ≠ 0) (h3 : 3 ∣ x) :
    List.Perm ((x.primeFactorsList.map (· % 11)).filter (· != 1))
      (3 :: (((x/3).primeFactorsList.map (· % 11)).filter (· != 1))) := by
  have hmul : 3 * (x / 3) = x := by
    rw [Nat.mul_comm, Nat.div_mul_cancel h3]
  have hq : x / 3 ≠ 0 := by
    intro he
    rw [he, Nat.mul_zero] at hmul
    exact hx hmul.symm
  have hp := Nat.perm_primeFactorsList_mul (a := 3) (b := x/3) (by decide) hq
  rw [hmul, Nat.primeFactorsList_prime (by decide : Nat.Prime 3)] at hp
  simpa using (hp.map (· % 11)).filter (· != 1)

/-- Reserving a factor of 3 removes exactly one occurrence of residue 3. -/
theorem eleven_filtered_factor_residue_three_count {x : ℕ}
    (hx : x ≠ 0) (h3 : 3 ∣ x) :
    ((x.primeFactorsList.map (· % 11)).filter (· != 1)).count 3 =
      (((x/3).primeFactorsList.map (· % 11)).filter (· != 1)).count 3 + 1 := by
  simpa using (eleven_filtered_factor_residues_perm hx h3).count_eq 3

private theorem elevenSquare_no_sum {a b : ℕ} (ha : SquareEleven a)
    (hb : SquareEleven b) : ¬ 11 ∣ a+b := by
  rw [Nat.dvd_iff_mod_eq_zero, Nat.add_mod a b 11]
  unfold SquareEleven at ha hb
  rcases ha with ha | ha | ha | ha | ha <;>
    rcases hb with hb | hb | hb | hb | hb <;> rw [ha,hb] <;> decide

private theorem elevenSquare_prod (l : List ℕ) (h : ∀ a ∈ l, SquareEleven a) :
    SquareEleven l.prod := by
  induction l with
  | nil => exact Or.inl rfl
  | cons a l ih =>
    exact squareEleven_mul (h a (List.mem_cons_self ..))
      (ih fun b hb => h b (List.mem_cons_of_mem a hb))

private theorem elevenSquare_allocation {l : List ℕ} {r s : ℕ}
    (h : ∀ a ∈ l, SquareEleven a) (hr : (r,s) ∈ elevenAllocationProducts l) :
    SquareEleven r ∧ SquareEleven s := by
  induction l generalizing r s with
  | nil =>
    simp [elevenAllocationProducts] at hr
    rcases hr with ⟨rfl,rfl⟩
    exact ⟨Or.inl rfl, Or.inl rfl⟩
  | cons a l ih =>
    have ha := h a (List.mem_cons_self ..)
    have hl : ∀ b ∈ l, SquareEleven b := fun b hb => h b (List.mem_cons_of_mem a hb)
    simp only [elevenAllocationProducts, List.mem_append] at hr
    rcases hr with (hr | hr) | hr
    · exact ih hl hr
    · obtain ⟨⟨u,v⟩,hm,he⟩ := List.mem_map.mp hr
      change (a*u,v) = (r,s) at he
      cases he
      obtain ⟨hu,hv⟩ := ih hl hm
      exact ⟨squareEleven_mul ha hu,hv⟩
    · obtain ⟨⟨u,v⟩,hm,he⟩ := List.mem_map.mp hr
      change (u,a*v) = (r,s) at he
      cases he
      obtain ⟨hu,hv⟩ := ih hl hm
      exact ⟨hu,squareEleven_mul ha hv⟩

/-- If every prime factor of x has a nonzero square residue modulo 11,
then even allocating the extra prime p cannot give a divisor-pair witness. -/
theorem eleven_all_square_full_product_no_sum {p x r s : ℕ}
    (hp : p.Prime) (hx : x ≠ 0) (hpx : p + 11 = 4*x)
    (hl : ∀ q ∈ x.primeFactorsList, SquareEleven q)
    (hd : r*s ∣ p*x) : ¬ 11 ∣ r+s := by
  have hxs := elevenSquare_prod x.primeFactorsList hl
  rw [Nat.prod_primeFactorsList hx] at hxs
  have h4x : SquareEleven (4*x) := squareEleven_mul (Or.inr (Or.inr (Or.inl rfl))) hxs
  have hps : SquareEleven p := by
    unfold SquareEleven at h4x ⊢
    rwa [← hpx, Nat.add_mod_right] at h4x
  have hm := Nat.perm_primeFactorsList_mul hp.ne_zero hx
  rw [Nat.primeFactorsList_prime hp, List.singleton_append] at hm
  have hall : ∀ q ∈ (p*x).primeFactorsList, SquareEleven q := by
    intro q hq
    rcases List.mem_cons.mp (hm.mem_iff.mp hq) with h | h
    · simpa only [h] using hps
    · exact hl q h
  obtain ⟨hr,hs⟩ := elevenSquare_allocation hall
    (eleven_allocation_of_mul_dvd (mul_ne_zero hp.ne_zero hx) hd)
  exact elevenSquare_no_sum hr hs

/-- This square-residue obstruction rules out only the specified first
denominator; it imposes no restriction on other first denominators. -/
theorem fixed_first_eleven_all_square_no_completion {p x : ℕ}
    (hp : p.Prime) (hp11 : 11 < p) (hpx : p + 11 = 4*x)
    (hl : ∀ q ∈ x.primeFactorsList, SquareEleven q) :
    ¬ (∃ y z : ℕ, x < y ∧ y < z ∧
      4 / (p : ℚ) = 1 / (x : ℚ) + 1 / (y : ℚ) + 1 / (z : ℚ)) := by
  intro h
  obtain ⟨r,s,_,_,hd,hm⟩ := (fixed_first_eleven_divisor_pair_iff hp hp11 hpx).mp h
  exact eleven_all_square_full_product_no_sum hp (by omega) hpx hl hd hm

/-- The all-square obstruction can be checked on the quotient list after
reserving one factor of 3 and dropping all occurrences of residue 1. -/
theorem fixed_first_eleven_quotient_all_square_no_completion {p x : ℕ}
    (hp : p.Prime) (hp11 : 11 < p) (hpx : p + 11 = 4*x) (h3 : 3 ∣ x)
    (hl : ∀ a ∈ (((x/3).primeFactorsList.map (· % 11)).filter (· != 1)),
      SquareEleven a) :
    ¬ (∃ y z : ℕ, x < y ∧ y < z ∧
      4 / (p : ℚ) = 1 / (x : ℚ) + 1 / (y : ℚ) + 1 / (z : ℚ)) := by
  apply fixed_first_eleven_all_square_no_completion hp hp11 hpx
  intro q hq
  by_cases he : q % 11 = 1
  · exact Or.inl he
  have hm : q % 11 ∈ x.primeFactorsList.map (· % 11) :=
    List.mem_map.mpr ⟨q, hq, rfl⟩
  have hf : q % 11 ∈ ((x.primeFactorsList.map (· % 11)).filter (· != 1)) :=
    List.mem_filter.mpr ⟨hm, by simp [he]⟩
  have hperm := eleven_filtered_factor_residues_perm (by omega : x ≠ 0) h3
  change SquareEleven q
  have hsq : SquareEleven (q % 11) := by
    rcases List.mem_cons.mp (hperm.mem_iff.mp hf) with h | h
    · rw [h]
      exact Or.inr (Or.inl rfl)
    · exact hl _ h
  simpa only [SquareEleven, Nat.mod_mod] using hsq

/-- Each allocation uses disjoint factor occurrences, so the product of
its two bucket products divides the product of the original list. -/
theorem eleven_allocation_mul_dvd_prod {l : List ℕ} {r s : ℕ}
    (hm : (r,s) ∈ elevenAllocationProducts l) : r*s ∣ l.prod := by
  induction l generalizing r s with
  | nil =>
    simp [elevenAllocationProducts] at hm
    rcases hm with ⟨rfl,rfl⟩
    decide
  | cons a l ih =>
    simp only [elevenAllocationProducts, List.mem_append] at hm
    rcases hm with (hm | hm) | hm
    · exact (ih hm).trans (Nat.dvd_mul_left l.prod a)
    · obtain ⟨⟨u,v⟩,hu,he⟩ := List.mem_map.mp hm
      change (a*u,v) = (r,s) at he
      cases he
      simpa only [List.prod_cons, mul_assoc] using (Nat.mul_dvd_mul_left a (ih hu))
    · obtain ⟨⟨u,v⟩,hu,he⟩ := List.mem_map.mp hm
      change (u,a*v) = (r,s) at he
      cases he
      simpa only [List.prod_cons, mul_left_comm a r] using (Nat.mul_dvd_mul_left a (ih hu))

/-- Allocating prime factor occurrences gives exactly the divisor pairs
whose product divides the original nonzero number. -/
theorem eleven_prime_factor_allocation_iff {n r s : ℕ} (hn : n ≠ 0) :
    (r,s) ∈ elevenAllocationProducts n.primeFactorsList ↔ r*s ∣ n := by
  constructor
  · intro h
    simpa only [Nat.prod_primeFactorsList hn] using eleven_allocation_mul_dvd_prod h
  · exact eleven_allocation_of_mul_dvd hn

/-- The factor-allocation test is exact for the fixed first denominator
`x = (p+11)/4`; it does not test any other first denominator. -/
theorem fixed_first_eleven_allocation_iff {p x : ℕ}
    (hp : p.Prime) (hp11 : 11 < p) (hpx : p + 11 = 4*x) :
    (∃ y z : ℕ, x < y ∧ y < z ∧
      4 / (p : ℚ) = 1 / (x : ℚ) + 1 / (y : ℚ) + 1 / (z : ℚ)) ↔
    (((elevenAllocationProducts (p*x).primeFactorsList).any
      (fun w => decide (11 ∣ w.1+w.2))) = true) := by
  have hn : p*x ≠ 0 := mul_ne_zero hp.ne_zero (by omega)
  rw [fixed_first_eleven_divisor_pair_iff hp hp11 hpx, List.any_eq_true]
  constructor
  · rintro ⟨r,s,_,_,hd,hm⟩
    exact ⟨(r,s),(eleven_prime_factor_allocation_iff hn).mpr hd,decide_eq_true hm⟩
  · rintro ⟨⟨r,s⟩,hl,hm⟩
    have hd := (eleven_prime_factor_allocation_iff hn).mp hl
    have hprod : r*s ≠ 0 := by
      intro hz
      rw [hz] at hd
      exact hn (Nat.eq_zero_of_zero_dvd hd)
    have hp' := mul_ne_zero_iff.mp hprod
    exact ⟨r,s,Nat.pos_of_ne_zero hp'.1,Nat.pos_of_ne_zero hp'.2,hd,of_decide_eq_true hm⟩

/-- An allocation of the filtered residues lifts to an allocation of the
original factors. The omitted factors can all remain unused. -/
theorem eleven_allocation_residue_lift (l : List ℕ) {a b : ℕ}
    (h : (a,b) ∈ elevenAllocationProducts ((l.map (· % 11)).filter (· != 1))) :
    ∃ r s, (r,s) ∈ elevenAllocationProducts l ∧
      r % 11 = a % 11 ∧ s % 11 = b % 11 := by
  induction l generalizing a b with
  | nil =>
    exact ⟨a,b,h,rfl,rfl⟩
  | cons x xs ih =>
    let tail := (xs.map (· % 11)).filter (· != 1)
    have ht : (x % 11 :: xs.map (· % 11)).filter (· != 1) =
        if x % 11 = 1 then tail else x % 11 :: tail := by
      by_cases hx : x % 11 = 1 <;> simp [hx, tail, List.filter_cons]
    simp only [List.map_cons, ht] at h
    split at h
    · obtain ⟨r,s,hrs,hr,hs⟩ := ih h
      exact ⟨r,s,by
        simp only [elevenAllocationProducts, List.mem_append]
        exact Or.inl (Or.inl hrs),hr,hs⟩
    · simp only [elevenAllocationProducts, List.mem_append] at h ⊢
      rcases h with (hm | hm) | hm
      · obtain ⟨r,s,hrs,hr,hs⟩ := ih hm
        exact ⟨r,s,Or.inl (Or.inl hrs),hr,hs⟩
      · obtain ⟨⟨u,v⟩,hu,he⟩ := List.mem_map.mp hm
        change (x % 11 * u,v) = (a,b) at he
        cases he
        obtain ⟨r,s,hrs,hr,hs⟩ := ih hu
        refine ⟨x*r,s,Or.inl (Or.inr (List.mem_map.mpr ⟨(r,s),hrs,rfl⟩)),?_,hs⟩
        rw [Nat.mul_mod x r 11, hr, Nat.mul_mod (x % 11) u 11, Nat.mod_mod]
      · obtain ⟨⟨u,v⟩,hu,he⟩ := List.mem_map.mp hm
        change (u,x % 11 * v) = (a,b) at he
        cases he
        obtain ⟨r,s,hrs,hr,hs⟩ := ih hu
        refine ⟨r,x*s,Or.inr (List.mem_map.mpr ⟨(r,s),hrs,rfl⟩),hr,?_⟩
        rw [Nat.mul_mod x s 11, hs, Nat.mul_mod (x % 11) v 11, Nat.mod_mod]

/-- The fixed-denominator test needs only the residues other than one,
with multiplicity. This equivalence still concerns just one denominator. -/
theorem fixed_first_eleven_filtered_allocation_iff {p x : ℕ}
    (hp : p.Prime) (hp11 : 11 < p) (hpx : p + 11 = 4*x) :
    (∃ y z : ℕ, x < y ∧ y < z ∧
      4 / (p : ℚ) = 1 / (x : ℚ) + 1 / (y : ℚ) + 1 / (z : ℚ)) ↔
    ((elevenAllocationProducts (((p*x).primeFactorsList.map (· % 11)).filter (· != 1))).any
      (fun w => decide (11 ∣ w.1+w.2))) = true := by
  rw [fixed_first_eleven_allocation_iff hp hp11 hpx, List.any_eq_true, List.any_eq_true]
  constructor
  · rintro ⟨⟨r,s⟩,hm,hd⟩
    obtain ⟨a,b,hab,ha,hb⟩ := eleven_allocation_residue_reduce _ hm
    refine ⟨(a,b),hab,decide_eq_true (Nat.dvd_of_mod_eq_zero ?_)⟩
    rw [Nat.add_mod a b 11,ha,hb,← Nat.add_mod r s 11]
    exact Nat.mod_eq_zero_of_dvd (of_decide_eq_true hd)
  · rintro ⟨⟨a,b⟩,hm,hd⟩
    obtain ⟨r,s,hrs,hr,hs⟩ := eleven_allocation_residue_lift _ hm
    refine ⟨(r,s),hrs,decide_eq_true (Nat.dvd_of_mod_eq_zero ?_)⟩
    rw [Nat.add_mod r s 11,hr,hs,← Nat.add_mod a b 11]
    exact Nat.mod_eq_zero_of_dvd (of_decide_eq_true hd)

/-- Keep one copy of each reachable pair of residues after each factor. -/
def elevenAllocationStates : List ℕ → Finset (ℕ × ℕ)
  | [] => {(1,1)}
  | a :: tail =>
    let t := elevenAllocationStates tail
    t ∪ t.image (fun (r,s) => (a*r % 11,s)) ∪
      t.image (fun (r,s) => (r,a*s % 11))

theorem mem_elevenAllocationStates (l : List ℕ) (w : ℕ × ℕ) :
    w ∈ elevenAllocationStates l ↔
      ∃ v ∈ elevenAllocationProducts l, (v.1 % 11, v.2 % 11) = w := by
  induction l generalizing w with
  | nil => simp [elevenAllocationStates, elevenAllocationProducts, eq_comm]
  | cons a l ih =>
    simp only [elevenAllocationStates, elevenAllocationProducts, Finset.mem_union,
      Finset.mem_image, List.mem_append]
    constructor
    · rintro ((h | h) | h)
      · obtain ⟨v,hv,rfl⟩ := (ih _).mp h
        exact ⟨v,Or.inl (Or.inl hv),rfl⟩
      · obtain ⟨u,hu,rfl⟩ := h
        obtain ⟨⟨r,s⟩,hv,rfl⟩ := (ih _).mp hu
        refine ⟨(a*r,s),Or.inl (Or.inr (List.mem_map.mpr ⟨(r,s),hv,rfl⟩)),?_⟩
        apply Prod.ext
        · exact (by rw [Nat.mul_mod a r 11, Nat.mul_mod a (r % 11) 11, Nat.mod_mod])
        · rfl
      · obtain ⟨u,hu,rfl⟩ := h
        obtain ⟨⟨r,s⟩,hv,rfl⟩ := (ih _).mp hu
        refine ⟨(r,a*s),Or.inr (List.mem_map.mpr ⟨(r,s),hv,rfl⟩),?_⟩
        apply Prod.ext
        · rfl
        · exact (by rw [Nat.mul_mod a s 11, Nat.mul_mod a (s % 11) 11, Nat.mod_mod])
    · rintro ⟨v,(h | h) | h,rfl⟩
      · exact Or.inl (Or.inl ((ih _).mpr ⟨v,h,rfl⟩))
      · obtain ⟨⟨r,s⟩,hv,rfl⟩ := List.mem_map.mp h
        refine Or.inl (Or.inr ⟨(r % 11,s % 11),(ih _).mpr ⟨(r,s),hv,rfl⟩,?_⟩)
        apply Prod.ext
        · exact (by symm; rw [Nat.mul_mod a r 11, Nat.mul_mod a (r % 11) 11, Nat.mod_mod])
        · rfl
      · obtain ⟨⟨r,s⟩,hv,rfl⟩ := List.mem_map.mp h
        refine Or.inr ⟨(r % 11,s % 11),(ih _).mpr ⟨(r,s),hv,rfl⟩,?_⟩
        apply Prod.ext
        · rfl
        · exact (by symm; rw [Nat.mul_mod a s 11, Nat.mul_mod a (s % 11) 11, Nat.mod_mod])

theorem elevenAllocationStates_card_le (l : List ℕ) :
    (elevenAllocationStates l).card ≤ 121 := by
  have h : elevenAllocationStates l ⊆ (Finset.range 11 ×ˢ Finset.range 11) := by
    intro w hw
    obtain ⟨v,_,rfl⟩ := (mem_elevenAllocationStates l w).mp hw
    simp [Nat.mod_lt _ (by decide : 0 < 11)]
  simpa using Finset.card_le_card h

theorem fixed_first_eleven_states_iff {p x : ℕ}
    (hp : p.Prime) (hp11 : 11 < p) (hpx : p + 11 = 4*x) :
    (∃ y z : ℕ, x < y ∧ y < z ∧
      4 / (p : ℚ) = 1 / (x : ℚ) + 1 / (y : ℚ) + 1 / (z : ℚ)) ↔
    ∃ w ∈ elevenAllocationStates (((p*x).primeFactorsList.map (· % 11)).filter (· != 1)),
      11 ∣ w.1+w.2 := by
  rw [fixed_first_eleven_filtered_allocation_iff hp hp11 hpx, List.any_eq_true]
  constructor
  · rintro ⟨v,hv,hd⟩
    refine ⟨(v.1 % 11,v.2 % 11), (mem_elevenAllocationStates _ _).mpr ⟨v,hv,rfl⟩, ?_⟩
    apply Nat.dvd_of_mod_eq_zero
    rw [← Nat.add_mod]
    exact Nat.mod_eq_zero_of_dvd (of_decide_eq_true hd)
  · rintro ⟨w,hw,hd⟩
    obtain ⟨v,hv,rfl⟩ := (mem_elevenAllocationStates _ _).mp hw
    refine ⟨v,hv,decide_eq_true (Nat.dvd_of_mod_eq_zero ?_)⟩
    rw [Nat.add_mod]
    exact Nat.mod_eq_zero_of_dvd hd

private instance elevenFact : Fact (Nat.Prime 11) := ⟨by decide⟩

/-- Store the reachable ratios of the two bucket products, rather than pairs. -/
def elevenAllocationRatios : List ℕ → Finset (ZMod 11)
  | [] => {1}
  | a :: l =>
    let R := elevenAllocationRatios l
    R ∪ R.image (fun r => (a : ZMod 11) * r) ∪
      R.image (fun r => r / (a : ZMod 11))

theorem mem_elevenAllocationRatios (l : List ℕ) (q : ZMod 11) :
    q ∈ elevenAllocationRatios l ↔
      ∃ w ∈ elevenAllocationProducts l, (w.1 : ZMod 11) / w.2 = q := by
  induction l generalizing q with
  | nil => simp [elevenAllocationRatios, elevenAllocationProducts, eq_comm]
  | cons a l ih =>
    simp only [elevenAllocationRatios, elevenAllocationProducts, Finset.mem_union,
      Finset.mem_image, List.mem_append]
    constructor
    · rintro ((h | h) | h)
      · obtain ⟨w, hw, hq⟩ := (ih q).mp h
        exact ⟨w, Or.inl (Or.inl hw), hq⟩
      · obtain ⟨u, hu, rfl⟩ := h
        obtain ⟨⟨r,s⟩, hw, rfl⟩ := (ih u).mp hu
        refine ⟨(a*r,s), Or.inl (Or.inr (List.mem_map.mpr ⟨(r,s), hw, rfl⟩)), ?_⟩
        simp [div_eq_mul_inv, mul_assoc]
      · obtain ⟨u, hu, rfl⟩ := h
        obtain ⟨⟨r,s⟩, hw, rfl⟩ := (ih u).mp hu
        refine ⟨(r,a*s), Or.inr (List.mem_map.mpr ⟨(r,s), hw, rfl⟩), ?_⟩
        simp [Nat.cast_mul, div_div, mul_comm]
    · rintro ⟨w, (h | h) | h, rfl⟩
      · exact Or.inl (Or.inl ((ih _).mpr ⟨w,h,rfl⟩))
      · obtain ⟨⟨r,s⟩, hw, rfl⟩ := List.mem_map.mp h
        refine Or.inl (Or.inr ⟨(r : ZMod 11) / s, (ih _).mpr ⟨(r,s),hw,rfl⟩, ?_⟩)
        simp [div_eq_mul_inv, mul_assoc]
      · obtain ⟨⟨r,s⟩, hw, rfl⟩ := List.mem_map.mp h
        refine Or.inr ⟨(r : ZMod 11) / s, (ih _).mpr ⟨(r,s),hw,rfl⟩, ?_⟩
        simp [Nat.cast_mul, div_div, mul_comm]

private theorem eleven_product_not_dvd {p x : ℕ}
    (hp : p.Prime) (hp11 : 11 < p) (hpx : p + 11 = 4*x) : ¬ 11 ∣ p*x := by
  have hp' : (11 : ℕ).Prime := by decide
  have hnp : ¬ (11 : ℕ) ∣ p := fun hd =>
    (Nat.ne_of_lt hp11) ((Nat.prime_dvd_prime_iff_eq hp' hp).mp hd)
  intro hd
  rcases hp'.dvd_mul.mp hd with h | ⟨k,hk⟩
  · exact hnp h
  · exact hnp ⟨4*k-1, by omega⟩

theorem elevenAllocationRatios_card_le {l : List ℕ} (hl : ¬ 11 ∣ l.prod) :
    (elevenAllocationRatios l).card ≤ 10 := by
  have h : elevenAllocationRatios l ⊆ (Finset.univ.erase (0 : ZMod 11)) := by
    intro q hq
    obtain ⟨⟨r,s⟩, hm, rfl⟩ := (mem_elevenAllocationRatios l q).mp hq
    have hn : (r : ZMod 11) * (s : ZMod 11) ≠ 0 := by
      intro hz
      have hd := (ZMod.natCast_zmod_eq_zero_iff_dvd (r*s) 11).mp
        (by simpa only [Nat.cast_mul] using hz)
      exact hl (hd.trans (eleven_allocation_mul_dvd_prod hm))
    exact Finset.mem_erase.mpr ⟨div_ne_zero
      (fun hz => hn (by simp [hz])) (fun hz => hn (by simp [hz])), Finset.mem_univ _⟩
  have hc : (Finset.univ.erase (0 : ZMod 11)).card = 10 := by decide
  exact hc ▸ Finset.card_le_card h

/-- Exact ratio test for the single starting denominator `x = (p+11)/4`. -/
theorem fixed_first_eleven_ratios_iff {p x : ℕ}
    (hp : p.Prime) (hp11 : 11 < p) (hpx : p + 11 = 4*x) :
    (∃ y z : ℕ, x < y ∧ y < z ∧
      4 / (p : ℚ) = 1 / (x : ℚ) + 1 / (y : ℚ) + 1 / (z : ℚ)) ↔
    (-1 : ZMod 11) ∈ elevenAllocationRatios (p*x).primeFactorsList := by
  rw [fixed_first_eleven_allocation_iff hp hp11 hpx, List.any_eq_true,
    mem_elevenAllocationRatios]
  have hne : p*x ≠ 0 := by
    exact Nat.mul_ne_zero hp.ne_zero (by omega)
  have hs {r s : ℕ} (hm : (r,s) ∈ elevenAllocationProducts (p*x).primeFactorsList) :
      (s : ZMod 11) ≠ 0 := by
    intro hz
    have hd := (ZMod.natCast_zmod_eq_zero_iff_dvd s 11).mp hz
    exact eleven_product_not_dvd hp hp11 hpx
      ((hd.trans (Nat.dvd_mul_left s r)).trans ((eleven_prime_factor_allocation_iff hne).mp hm))
  constructor
  · rintro ⟨⟨r,s⟩, hm, hd⟩
    have hz : (r : ZMod 11) + (s : ZMod 11) = 0 := by
      rw [← Nat.cast_add, ZMod.natCast_zmod_eq_zero_iff_dvd]
      exact of_decide_eq_true hd
    refine ⟨(r,s), hm, (div_eq_iff (hs hm)).mpr ?_⟩
    simpa using (eq_neg_of_add_eq_zero_left hz)
  · rintro ⟨⟨r,s⟩, hm, he⟩
    have he' : (r : ZMod 11) = -(s : ZMod 11) := by
      simpa using (div_eq_iff (hs hm)).mp he
    refine ⟨(r,s), hm, decide_eq_true ?_⟩
    rw [← ZMod.natCast_zmod_eq_zero_iff_dvd, Nat.cast_add, he', neg_add_cancel]


theorem fixed_first_eleven_ratios_card_le {p x : ℕ}
    (hp : p.Prime) (hp11 : 11 < p) (hpx : p + 11 = 4*x) :
    (elevenAllocationRatios (p*x).primeFactorsList).card ≤ 10 := by
  apply elevenAllocationRatios_card_le
  rw [Nat.prod_primeFactorsList (Nat.mul_ne_zero hp.ne_zero (by omega))]
  exact eleven_product_not_dvd hp hp11 hpx

/-- Choose one representative for the pair consisting of a ratio and its inverse. -/
def elevenCanon (r : ZMod 11) : ZMod 11 :=
  if r.val ≤ r⁻¹.val then r else r⁻¹

private theorem elevenCanon_inv (r : ZMod 11) :
    elevenCanon r⁻¹ = elevenCanon r := by
  unfold elevenCanon
  rw [inv_inv]
  split <;> split
  · exact ZMod.val_injective 11 (Nat.le_antisymm ‹r⁻¹.val ≤ r.val› ‹r.val ≤ r⁻¹.val›)
  · rfl
  · rfl
  · omega

private def elevenFoldStep (a r : ZMod 11) : Finset (ZMod 11) :=
  {elevenCanon r, elevenCanon (a * r), elevenCanon (r / a)}

private theorem elevenFoldStep_inv (a r : ZMod 11) :
    elevenFoldStep a r⁻¹ = elevenFoldStep a r := by
  have h₁ : elevenCanon (a * r⁻¹) = elevenCanon (r / a) := by
    rw [← elevenCanon_inv (r / a)]
    simp [div_eq_mul_inv, mul_comm]
  have h₂ : elevenCanon (r⁻¹ / a) = elevenCanon (a * r) := by
    rw [← elevenCanon_inv (a * r)]
    simp [div_eq_mul_inv, mul_comm]
  ext q
  simp only [elevenFoldStep, Finset.mem_insert, Finset.mem_singleton, elevenCanon_inv, h₁, h₂]
  tauto

private theorem elevenFoldStep_canon (a r : ZMod 11) :
    elevenFoldStep a (elevenCanon r) = elevenFoldStep a r := by
  unfold elevenCanon
  split
  · rfl
  · exact elevenFoldStep_inv a r

/-- The same ratio search with inverse ratios stored as a single state. -/
def elevenFoldedRatios : List ℕ → Finset (ZMod 11)
  | [] => {elevenCanon 1}
  | a :: l => (elevenFoldedRatios l).biUnion (elevenFoldStep a)

/-- Folding never introduces spurious states or loses a reachable inverse class. -/
theorem elevenFoldedRatios_eq_image (l : List ℕ) :
    elevenFoldedRatios l = (elevenAllocationRatios l).image elevenCanon := by
  induction l with
  | nil => simp [elevenFoldedRatios, elevenAllocationRatios]
  | cons a l ih =>
    ext q
    simp only [elevenFoldedRatios, ih, Finset.mem_biUnion, Finset.mem_image]
    simp only [elevenAllocationRatios, Finset.mem_union, Finset.mem_image]
    constructor
    · rintro ⟨_, ⟨r, hr, rfl⟩, hq⟩
      rw [elevenFoldStep_canon] at hq
      simp only [elevenFoldStep, Finset.mem_insert, Finset.mem_singleton] at hq
      rcases hq with h | h | h
      · exact ⟨r, Or.inl (Or.inl hr), h.symm⟩
      · exact ⟨_, Or.inl (Or.inr ⟨r, hr, rfl⟩), h.symm⟩
      · exact ⟨_, Or.inr ⟨r, hr, rfl⟩, h.symm⟩
    · rintro ⟨s, (h | h) | h, rfl⟩
      · exact ⟨elevenCanon s, ⟨s,h,rfl⟩, by
          rw [elevenFoldStep_canon]; simp [elevenFoldStep]⟩
      · obtain ⟨r, hr, rfl⟩ := h
        exact ⟨elevenCanon r, ⟨r,hr,rfl⟩, by
          rw [elevenFoldStep_canon]; simp [elevenFoldStep]⟩
      · obtain ⟨r, hr, rfl⟩ := h
        exact ⟨elevenCanon r, ⟨r,hr,rfl⟩, by
          rw [elevenFoldStep_canon]; simp [elevenFoldStep]⟩

private theorem elevenCanon_neg_one_iff (r : ZMod 11) :
    elevenCanon r = -1 ↔ r = -1 := by
  unfold elevenCanon
  split
  · rfl
  · constructor
    · intro h
      simpa using congrArg Inv.inv h
    · intro h
      simp [h]

/-- Accepting the inverse class of −1 is equivalent to reaching −1 itself. -/
theorem mem_elevenFoldedRatios_neg_one (l : List ℕ) :
    (-1 : ZMod 11) ∈ elevenFoldedRatios l ↔ (-1 : ZMod 11) ∈ elevenAllocationRatios l := by
  rw [elevenFoldedRatios_eq_image, Finset.mem_image]
  constructor
  · rintro ⟨r, hr, h⟩
    rw [(elevenCanon_neg_one_iff r).mp h] at hr
    exact hr
  · intro h
    exact ⟨-1, h, (elevenCanon_neg_one_iff _).mpr rfl⟩

private def elevenFoldReps : Finset (ZMod 11) := {1, 2, 3, 5, 7, 10}

private theorem elevenCanon_mem_reps (r : ZMod 11) (hr : r ≠ 0) :
    elevenCanon r ∈ elevenFoldReps := by
  fin_cases r
  · exact (hr rfl).elim
  · change elevenCanon (1 : ZMod 11) ∈ elevenFoldReps
    unfold elevenCanon
    rw [ZMod.inv_eq_of_mul_eq_one 11 (1 : ZMod 11) 1 (by decide)]
    decide
  · change elevenCanon (2 : ZMod 11) ∈ elevenFoldReps
    unfold elevenCanon
    rw [ZMod.inv_eq_of_mul_eq_one 11 (2 : ZMod 11) 6 (by decide)]
    decide
  · change elevenCanon (3 : ZMod 11) ∈ elevenFoldReps
    unfold elevenCanon
    rw [ZMod.inv_eq_of_mul_eq_one 11 (3 : ZMod 11) 4 (by decide)]
    decide
  · change elevenCanon (4 : ZMod 11) ∈ elevenFoldReps
    unfold elevenCanon
    rw [ZMod.inv_eq_of_mul_eq_one 11 (4 : ZMod 11) 3 (by decide)]
    decide
  · change elevenCanon (5 : ZMod 11) ∈ elevenFoldReps
    unfold elevenCanon
    rw [ZMod.inv_eq_of_mul_eq_one 11 (5 : ZMod 11) 9 (by decide)]
    decide
  · change elevenCanon (6 : ZMod 11) ∈ elevenFoldReps
    unfold elevenCanon
    rw [ZMod.inv_eq_of_mul_eq_one 11 (6 : ZMod 11) 2 (by decide)]
    decide
  · change elevenCanon (7 : ZMod 11) ∈ elevenFoldReps
    unfold elevenCanon
    rw [ZMod.inv_eq_of_mul_eq_one 11 (7 : ZMod 11) 8 (by decide)]
    decide
  · change elevenCanon (8 : ZMod 11) ∈ elevenFoldReps
    unfold elevenCanon
    rw [ZMod.inv_eq_of_mul_eq_one 11 (8 : ZMod 11) 7 (by decide)]
    decide
  · change elevenCanon (9 : ZMod 11) ∈ elevenFoldReps
    unfold elevenCanon
    rw [ZMod.inv_eq_of_mul_eq_one 11 (9 : ZMod 11) 5 (by decide)]
    decide
  · change elevenCanon (10 : ZMod 11) ∈ elevenFoldReps
    unfold elevenCanon
    rw [ZMod.inv_eq_of_mul_eq_one 11 (10 : ZMod 11) 10 (by decide)]
    decide

theorem elevenFoldedRatios_card_le {l : List ℕ} (hl : ¬ 11 ∣ l.prod) :
    (elevenFoldedRatios l).card ≤ 6 := by
  rw [elevenFoldedRatios_eq_image]
  have hs : (elevenAllocationRatios l).image elevenCanon ⊆ elevenFoldReps := by
    intro q hq
    obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hq
    apply elevenCanon_mem_reps
    obtain ⟨⟨s,t⟩, hm, rfl⟩ := (mem_elevenAllocationRatios l r).mp hr
    have hn : (s : ZMod 11) * (t : ZMod 11) ≠ 0 := by
      intro hz
      have hd := (ZMod.natCast_zmod_eq_zero_iff_dvd (s*t) 11).mp
        (by simpa only [Nat.cast_mul] using hz)
      exact hl (hd.trans (eleven_allocation_mul_dvd_prod hm))
    exact div_ne_zero (fun h => hn (by simp [h])) (fun h => hn (by simp [h]))
  have hc : elevenFoldReps.card = 6 := by decide
  exact hc ▸ Finset.card_le_card hs

/-- The exact fixed-denominator test using at most six inverse classes. -/
theorem fixed_first_eleven_folded_iff {p x : ℕ}
    (hp : p.Prime) (hp11 : 11 < p) (hpx : p + 11 = 4*x) :
    (∃ y z : ℕ, x < y ∧ y < z ∧
      4 / (p : ℚ) = 1 / (x : ℚ) + 1 / (y : ℚ) + 1 / (z : ℚ)) ↔
    (-1 : ZMod 11) ∈ elevenFoldedRatios (p*x).primeFactorsList := by
  rw [mem_elevenFoldedRatios_neg_one, fixed_first_eleven_ratios_iff hp hp11 hpx]

theorem fixed_first_eleven_folded_card_le {p x : ℕ}
    (hp : p.Prime) (hp11 : 11 < p) (hpx : p + 11 = 4*x) :
    (elevenFoldedRatios (p*x).primeFactorsList).card ≤ 6 := by
  apply elevenFoldedRatios_card_le
  rw [Nat.prod_primeFactorsList (Nat.mul_ne_zero hp.ne_zero (by omega))]
  exact eleven_product_not_dvd hp hp11 hpx

private theorem elevenCanon_idem (r : ZMod 11) :
    elevenCanon (elevenCanon r) = elevenCanon r := by
  rcases (show elevenCanon r = r ∨ elevenCanon r = r⁻¹ by
    unfold elevenCanon
    split <;> simp) with h | h
  · exact congrArg elevenCanon h
  · exact (congrArg elevenCanon h).trans (elevenCanon_inv r)

private theorem elevenFoldedRatios_subset_cons (a : ℕ) (l : List ℕ) :
    elevenFoldedRatios l ⊆ elevenFoldedRatios (a :: l) := by
  intro r hr
  have h : elevenCanon r = r := by
    rw [elevenFoldedRatios_eq_image] at hr
    obtain ⟨q, _, rfl⟩ := Finset.mem_image.mp hr
    exact elevenCanon_idem q
  exact Finset.mem_biUnion.mpr ⟨r, hr, by simp [elevenFoldStep, h]⟩

private theorem elevenFoldedRatios_prune (l : List ℕ) :
    ∃ w : List ℕ, w.Sublist l ∧ elevenFoldedRatios w = elevenFoldedRatios l ∧
      w.length + 1 ≤ (elevenFoldedRatios l).card := by
  induction l with
  | nil => exact ⟨[], List.Sublist.slnil, rfl, by simp [elevenFoldedRatios]⟩
  | cons a l ih =>
    obtain ⟨w, hw, he, hc⟩ := ih
    by_cases h : elevenFoldedRatios l = elevenFoldedRatios (a :: l)
    · exact ⟨w, hw.cons a, he.trans h, h ▸ hc⟩
    · have hlt := Finset.card_lt_card
        (Finset.ssubset_iff_subset_ne.mpr ⟨elevenFoldedRatios_subset_cons a l, h⟩)
      refine ⟨a :: w, hw.cons₂ a, ?_, ?_⟩
      · simp only [elevenFoldedRatios, he]
      · simp only [List.length_cons]
        omega

/-- At most five factor occurrences suffice to preserve the whole folded search,
not merely its answer at the target ratio. -/
theorem elevenFoldedRatios_short_sublist {l : List ℕ} (hl : ¬ 11 ∣ l.prod) :
    ∃ w : List ℕ, w.Sublist l ∧ w.length ≤ 5 ∧
      elevenFoldedRatios w = elevenFoldedRatios l := by
  obtain ⟨w, hw, he, hc⟩ := elevenFoldedRatios_prune l
  have hb := elevenFoldedRatios_card_le hl
  exact ⟨w, hw, by omega, he⟩

private theorem elevenFoldedRatios_mono {w l : List ℕ} (h : w.Sublist l) :
    elevenFoldedRatios w ⊆ elevenFoldedRatios l := by
  induction h with
  | slnil => exact fun _ hx => hx
  | cons a h ih => exact fun _ hx => elevenFoldedRatios_subset_cons a _ (ih hx)
  | cons₂ a h ih =>
    intro q hq
    simp only [elevenFoldedRatios, Finset.mem_biUnion] at hq ⊢
    obtain ⟨r, hr, hs⟩ := hq
    exact ⟨r, ih hr, hs⟩

/-- A selected value can be retained by adding at most one occurrence to a sublist. -/
private theorem sublist_extend_to_mem {a : ℕ} {w l : List ℕ}
    (h : w.Sublist l) (ha : a ∈ l) :
    ∃ v : List ℕ, w.Sublist v ∧ v.Sublist l ∧ a ∈ v ∧ v.length ≤ w.length + 1 := by
  induction h with
  | slnil => simp at ha
  | @cons w l b h ih =>
    rcases List.mem_cons.mp ha with rfl | ha
    · exact ⟨a :: w, List.Sublist.cons a (List.Sublist.refl w),
        List.Sublist.cons₂ a h, by simp, by simp⟩
    · obtain ⟨v, hwv, hv, hm, hl⟩ := ih ha
      exact ⟨v, hwv, List.Sublist.cons b hv, hm, hl⟩
  | @cons₂ w l b h ih =>
    rcases List.mem_cons.mp ha with rfl | ha
    · exact ⟨a :: w, List.Sublist.refl _, List.Sublist.cons₂ a h, by simp, by simp⟩
    · obtain ⟨v, hwv, hv, hm, hl⟩ := ih ha
      exact ⟨b :: v, List.Sublist.cons₂ b hwv, List.Sublist.cons₂ b hv,
        List.mem_cons_of_mem _ hm, by simp only [List.length_cons]; omega⟩

/-- Preserve all folded states while insisting that one marked value is retained.
The bound of six pays at most one occurrence over unmarked state compression. -/
theorem elevenFoldedRatios_short_sublist_with_factor {a : ℕ} {l : List ℕ}
    (hn : ¬ 11 ∣ l.prod) (ha : a ∈ l) :
    ∃ v : List ℕ, v.Sublist l ∧ a ∈ v ∧ v.length ≤ 6 ∧
      elevenFoldedRatios v = elevenFoldedRatios l := by
  obtain ⟨w, hw, hl, he⟩ := elevenFoldedRatios_short_sublist hn
  obtain ⟨v, hwv, hv, hm, hlen⟩ := sublist_extend_to_mem hw ha
  refine ⟨v, hv, hm, by omega, Finset.Subset.antisymm (elevenFoldedRatios_mono hv) ?_⟩
  rw [← he]
  exact elevenFoldedRatios_mono hwv

/-- There is an ordered completion at the prescribed first denominator exactly
when at most five prime-factor occurrences can produce the target ratio. -/
theorem fixed_first_eleven_short_witness_iff {p x : ℕ}
    (hp : p.Prime) (hp11 : 11 < p) (hpx : p + 11 = 4*x) :
    (∃ y z : ℕ, x < y ∧ y < z ∧
      4 / (p : ℚ) = 1 / (x : ℚ) + 1 / (y : ℚ) + 1 / (z : ℚ)) ↔
    ∃ w : List ℕ, w.Sublist (p*x).primeFactorsList ∧ w.length ≤ 5 ∧
      (-1 : ZMod 11) ∈ elevenFoldedRatios w := by
  have hn : ¬ 11 ∣ (p*x).primeFactorsList.prod := by
    rw [Nat.prod_primeFactorsList (Nat.mul_ne_zero hp.ne_zero (by omega))]
    exact eleven_product_not_dvd hp hp11 hpx
  rw [fixed_first_eleven_folded_iff hp hp11 hpx]
  constructor
  · intro h
    obtain ⟨w, hw, hl, he⟩ := elevenFoldedRatios_short_sublist hn
    exact ⟨w, hw, hl, by rwa [he]⟩
  · rintro ⟨w, hw, _, ht⟩
    exact elevenFoldedRatios_mono hw ht

/-- For the shift-11 test in the residual class 121, at most six factors
preserve the folded states and keep a genuine occurrence of 3. This is
a finite search reduction, not a bound of four or a completion theorem. -/
theorem fixed_first_eleven_121_reserved_three_sublist {p x : ℕ}
    (hp : p.Prime) (hp11 : 11 < p) (hpx : p + 11 = 4*x) (hc : p % 840 = 121) :
    ∃ v : List ℕ, v.Sublist (p*x).primeFactorsList ∧ 3 ∈ v ∧ v.length ≤ 6 ∧
      elevenFoldedRatios v = elevenFoldedRatios (p*x).primeFactorsList := by
  have hne : p*x ≠ 0 := Nat.mul_ne_zero hp.ne_zero (by omega)
  have hd : 3 ∣ x := by
    rw [Nat.dvd_iff_mod_eq_zero]
    omega
  have h3 : 3 ∈ (p*x).primeFactorsList :=
    (Nat.mem_primeFactorsList hne).mpr ⟨by decide, hd.trans (Nat.dvd_mul_left _ _)⟩
  apply elevenFoldedRatios_short_sublist_with_factor _ h3
  rw [Nat.prod_primeFactorsList hne]
  exact eleven_product_not_dvd hp hp11 hpx

/-- Replacing each multiplicative input by its residue does not change the
reachable folded ratios. No coprimality hypothesis is needed. -/
theorem elevenFoldedRatios_map_mod (l : List ℕ) :
    elevenFoldedRatios (l.map (· % 11)) = elevenFoldedRatios l := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp only [List.map_cons, elevenFoldedRatios, ih]
    have ha : ((a % 11 : ℕ) : ZMod 11) = (a : ZMod 11) := by
      exact ZMod.natCast_mod a 11
    rw [ha]

/-- Only the residue multiset matters for folded reachability: rearranging
the input does not change the reachable states. -/
theorem elevenFoldedRatios_perm {l m : List ℕ} (hm : l.Perm m) :
    elevenFoldedRatios l = elevenFoldedRatios m := by
  have hr : elevenAllocationRatios l = elevenAllocationRatios m := by
    ext q
    simp only [mem_elevenAllocationRatios]
    constructor
    · rintro ⟨w, hw, hq⟩
      exact ⟨w, (eleven_allocation_perm hm).mem_iff.mp hw, hq⟩
    · rintro ⟨w, hw, hq⟩
      exact ⟨w, (eleven_allocation_perm hm).mem_iff.mpr hw, hq⟩
  rw [elevenFoldedRatios_eq_image, elevenFoldedRatios_eq_image, hr]

/-- A witness among residues lifts to actual occurrences, with lengths and
the full state set preserved. Repeated residues are not deduplicated. -/
theorem elevenFoldedRatios_lift_residue_sublist {v l : List ℕ}
    (hv : v.Sublist (l.map (· % 11))) :
    ∃ w : List ℕ, w.Sublist l ∧ w.map (· % 11) = v ∧
      w.length = v.length ∧ elevenFoldedRatios w = elevenFoldedRatios v := by
  obtain ⟨w, hw, he⟩ := List.sublist_map_iff.mp hv
  refine ⟨w, hw, he.symm, ?_, ?_⟩
  · simpa using congrArg List.length he.symm
  · rw [he, elevenFoldedRatios_map_mod]

/-- Witness searches at any given length bound are interchangeable between the
actual list and the list of residues, including for the target ratio `-1`. -/
theorem elevenFoldedRatios_residue_witness_iff (l : List ℕ) (q : ZMod 11) (k : ℕ) :
    (∃ w : List ℕ, w.Sublist l ∧ w.length ≤ k ∧ q ∈ elevenFoldedRatios w) ↔
    ∃ v : List ℕ, v.Sublist (l.map (· % 11)) ∧ v.length ≤ k ∧
      q ∈ elevenFoldedRatios v := by
  constructor
  · rintro ⟨w, hw, hlen, hq⟩
    refine ⟨w.map (· % 11), hw.map _, by simpa using hlen, ?_⟩
    rwa [elevenFoldedRatios_map_mod]
  · rintro ⟨v, hv, hlen, hq⟩
    obtain ⟨w, hw, _, hlength, hstates⟩ := elevenFoldedRatios_lift_residue_sublist hv
    exact ⟨w, hw, by rwa [hlength], by rwa [hstates]⟩

/-- For the prescribed first denominator, a witness of at most five residue
occurrences suffices, and every ordered completion yields one. -/
theorem fixed_first_eleven_residue_witness_iff {p x : ℕ}
    (hp : p.Prime) (hp11 : 11 < p) (hpx : p + 11 = 4*x) :
    (∃ y z : ℕ, x < y ∧ y < z ∧
      4 / (p : ℚ) = 1 / (x : ℚ) + 1 / (y : ℚ) + 1 / (z : ℚ)) ↔
    ∃ v : List ℕ, v.Sublist ((p*x).primeFactorsList.map (· % 11)) ∧ v.length ≤ 5 ∧
      (-1 : ZMod 11) ∈ elevenFoldedRatios v := by
  rw [fixed_first_eleven_short_witness_iff hp hp11 hpx]
  exact elevenFoldedRatios_residue_witness_iff _ _ _

end ErdosStraus
