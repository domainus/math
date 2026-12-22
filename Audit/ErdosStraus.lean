import Mathlib.Data.List.Sublists
import Mathlib.Tactic.NormNum.Prime
import Math.ErdosStraus
import Math.ReducedRemainder
import Math.SecondCandidate
import Math.SplitDivisor
import Math.FourthCandidate
import Math.ThirdCandidate

open ErdosStraus

#print axioms even_case
#print axioms three_mod_four
#print axioms two_mod_three
#print axioms five_mod_eight
#print axioms scale
#print axioms prime_outside_residual
#print axioms conjecture_iff_residual_primes

example : HasExpansion 4 := even_case 2 (by decide)
example : HasExpansion 7 := three_mod_four 1
example : HasExpansion 11 := two_mod_three 3 (by decide)
example : HasExpansion 13 := five_mod_eight 1
example : HasExpansion 33 := scale (three_mod_four 0) 11 (by decide)

#print axioms thirteen_mod_twenty
#print axioms seventeen_mod_twenty
#print axioms three_mod_seven
#print axioms five_mod_seven
#print axioms six_mod_seven
#print axioms conjecture_iff_residual840

example : HasExpansion 193 := thirteen_mod_twenty 9
example : HasExpansion 337 := seventeen_mod_twenty 16
example : HasExpansion 241 := three_mod_seven 34 (by decide)
example : HasExpansion 1321 := five_mod_seven 188 (by decide)
example : HasExpansion 601 := six_mod_seven 85 (by decide)
example : Residual840 (1009 % 840) := by decide
example : ¬ Residual840 (193 % 840) := by decide

#print axioms typeII_of_identity
#print axioms oblath_of_dvd_add_one
#print axioms conjecture_iff_residual840_without_oblath

-- Remainder 361 mod 840: the second-stage filter applies where the first sieve does not.
example : Residual840 (20521 % 840) := by decide
example : HasExpansion 20521 :=
  oblath_of_dvd_add_one (q := 31) (by decide) (by decide) (by decide)
example : (4 / (20521 : ℚ)) = 1 / 5296 + 1 / 164168 + 1 / 108679216 := by norm_num

#print axioms hasExpansion_iff_positive_of_prime_mod_four
#print axioms conjecture_iff_residual840_positive

-- The same certificate now works written in descending order.
example (hp : (20521 : ℕ).Prime) : HasExpansion 20521 :=
  (hasExpansion_iff_positive_of_prime_mod_four hp (by decide)).mpr
    ⟨108679216, 164168, 5296, by decide, by decide, by decide, by norm_num⟩

#print axioms seven_mod_eleven
#print axioms fifteen_mod_nineteen
#print axioms nineteen_mod_twenty_three
#print axioms conjecture_iff_residual840_after_fixed_typeII

example : Residual840 (1129 % 840) := by decide
-- 1130 = 2 * 5 * 113; none of its divisors is 3 modulo 4.
example : HasExpansion 1129 := seven_mod_eleven (by decide)
-- Here b = 308 and c = 3.
example : (4 / (1129 : ℚ)) = 1 / 308 + 1 / 3387 + 1 / 1043196 := by norm_num

#print axioms salez14b_of_identity
#print axioms typeII_of_dvd_add_four
#print axioms conjecture_iff_residual840_after_shifted_divisor
#print axioms conjecture_iff_residual840_after_salez14b

example : HasExpansion 3049 :=
  typeII_of_dvd_add_four (q := 43) (by decide) (by decide) (by decide)
example : (4 / (3049 : ℚ)) = 1 / 780 + 1 / 33539 + 1 / 26160420 := by norm_num
example : HasSalez14bCertificate 1009 :=
  ⟨3, 253, 23, 11, 4, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide⟩
example : HasExpansion 1009 :=
  salez14b_of_identity (f := 3) (x := 253) (d := 23) (e := 11) (t := 4)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
example : (4 / (1009 : ℚ)) = 1 / 253 + 1 / 92828 + 1 / 1021108 := by norm_num

#print axioms typeII_of_shifted_multiple
#print axioms conjecture_iff_residual840_after_variable_typeII

example : HasExpansion 2521 :=
  typeII_of_shifted_multiple (a := 4) (c := 3) (q := 47) (k := 55)
    (by decide) (by decide) (by decide) (by decide) (by decide)
example : (4 / (2521 : ℚ)) = 1 / 644 + 1 / 30252 + 1 / 1217643 := by norm_num

example : HasExpansion 66529 :=
  typeII_of_shifted_multiple (a := 8) (c := 3) (q := 95) (k := 703)
    (by decide) (by decide) (by decide) (by decide) (by decide)
example : (4 / (66529 : ℚ)) = 1 / 16808 + 1 / 1596696 + 1 / 419332287 := by norm_num

#print axioms fixed_first_iff_factorization

example : HasExpansion 3842281 :=
  typeII_of_shifted_multiple (a := 2) (c := 6) (q := 47) (k := 81751)
    (by decide) (by decide) (by decide) (by decide) (by decide)
example : (4 / (3842281 : ℚ)) = 1 / 981008 + 1 / 46107372 + 1 / 11307925197744 :=
  (fixed_first_iff_factorization
    (n := 3842281) (x := 981008) (y := 46107372) (z := 11307925197744)
    (by decide) (by decide) (by decide) (by decide) (by decide)).mpr (by decide)

example : HasExpansion 5410441 :=
  typeII_of_shifted_multiple (a := 2) (c := 24) (q := 191) (k := 28327)
    (by decide) (by decide) (by decide) (by decide) (by decide)
example : (4 / (5410441 : ℚ)) = 1 / 1359692 + 1 / 259701168 + 1 / 88278400130064 :=
  (fixed_first_iff_factorization
    (n := 5410441) (x := 1359692) (y := 259701168) (z := 88278400130064)
    (by decide) (by decide) (by decide) (by decide) (by decide)).mpr (by decide)

example : HasExpansion 25569769 :=
  typeII_of_shifted_multiple (a := 4) (c := 3) (q := 47) (k := 544039)
    (by decide) (by decide) (by decide) (by decide) (by decide)
example : (4 / (25569769 : ℚ)) = 1 / 6528452 + 1 / 306837228 + 1 / 125198257175691 :=
  (fixed_first_iff_factorization
    (n := 25569769) (x := 6528452) (y := 306837228) (z := 125198257175691)
    (by decide) (by decide) (by decide) (by decide) (by decide)).mpr (by decide)

example : HasExpansion 86083321 :=
  typeII_of_shifted_multiple (a := 16) (c := 524) (q := 33535) (k := 2567)
    (by decide) (by decide) (by decide) (by decide) (by decide)
example : (4 / (86083321 : ℚ)) = 1 / 21521472 + 1 / 721722563264 + 1 / 60673952879118768 :=
  (fixed_first_iff_factorization
    (n := 86083321) (x := 21521472) (y := 721722563264) (z := 60673952879118768)
    (by decide) (by decide) (by decide) (by decide) (by decide)).mpr (by decide)

#print axioms first_denominator_bounds
#print axioms hasExpansion_iff_bounded_factorization

-- The factor-pair search gives an ordered solution with its 27th candidate x.
example : HasExpansion 8803369 :=
  (hasExpansion_iff_bounded_factorization (by decide)).mpr
    ⟨2200869, 181085300330, 3293760527702370, by decide, by decide, by decide,
      by decide, by decide, by decide⟩

#print axioms reduced_remainder_iff_one_divisor
#print axioms fixed_first_iff_reduced_one_divisor

example : HasExpansion 6 := by
  have hab : IsCoprime (1 : ℤ) 6 := ⟨1, 0, by decide⟩
  obtain ⟨y, z, hy, hz, h⟩ :=
    (fixed_first_iff_reduced_one_divisor (n := 6) (x := 2) (k := 2)
      (by decide) (by decide) (by decide) (by decide) (by decide)
      hab (by decide) (by decide)).mpr
      ⟨3, by decide, by decide, ⟨12, by decide⟩, ⟨9, by decide⟩, by decide⟩
  exact ⟨2, y, z, by decide, hy, hz, h⟩

example : HasExpansion 13 := by
  have hab : IsCoprime (3 : ℤ) 52 := ⟨-17, 1, by decide⟩
  obtain ⟨y, z, hy, hz, h⟩ :=
    (fixed_first_iff_reduced_one_divisor (n := 13) (x := 4) (k := 1)
      (by decide) (by decide) (by decide) (by decide) (by decide)
      hab (by decide) (by decide)).mpr
      ⟨2, by decide, by decide, ⟨1352, by decide⟩, ⟨18, by decide⟩, by decide⟩
  exact ⟨4, y, z, by decide, hy, hz, h⟩

#print axioms fixed_first_seven_of_factor
#print axioms second_candidate_iff_prime_factor
#print axioms residual840_second_candidate_iff

-- The residue-five construction applies even though no divisor of x is 6 mod 7.
example : HasExpansion 66721 := by
  have hcop : IsCoprime (7 : ℤ) (66721 * 16682) :=
    ⟨-318011349, 2, by decide⟩
  obtain ⟨y, z, hy, hz, he⟩ := fixed_first_seven_of_factor
    (n := 66721) (x := 16682) (q := 19) (t := 29290519)
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) hcop (by decide)
  exact ⟨16682, y, z, by decide, hy, hz, he⟩

example : (4 / (66721 : ℚ)) = 1/16682 + 1/175743114 + 1/1669559583 :=
  (fixed_first_iff_factorization
    (n := 66721) (x := 16682) (y := 175743114) (z := 1669559583)
    (by decide) (by decide) (by decide) (by decide) (by decide)).mpr (by decide)

#print axioms reduced_remainder_iff_coprime_split
#print axioms fixed_first_iff_reduced_coprime_split

-- For the third candidate at n = 559561, a coprime split gives the expansion.
example : HasExpansion 559561 := by
  have hc : IsCoprime (11 : ℤ) (559561 * 139893) := by
    refine ⟨?_, ?_, ?_⟩
    · exact -7116242452
    · exact 1
    · decide
  obtain ⟨y, z, hy, hz, he⟩ :=
    (fixed_first_iff_reduced_coprime_split (n := 559561) (x := 139893) (k := 1)
      (by decide) (by decide) (by decide) (by decide) (by decide) hc
      (by decide) (by decide) (by decide)).mpr
      ⟨3, 1534875823, by decide, by decide, ⟨1023250549, -2, by decide⟩, by decide, by decide⟩
  exact ⟨139893, y, z, by decide, hy, hz, he⟩

#print axioms fixed_first_fifteen_iff_prime_factor
#print axioms residual840_fourth_candidate_iff

example : (4 / (2689 : ℚ)) = 1/676 + 1/139828 + 1/908882 :=
  (fixed_first_iff_factorization (n := 2689) (x := 676) (y := 139828) (z := 908882)
    (by decide) (by decide) (by decide) (by decide) (by decide)).mpr (by decide)

#print axioms fixed_first_eleven_of_prime_factor
#print axioms residual840_third_candidate_of_prime_factor

-- Concrete ordered completions from the three split constructions.
example : (1305 : ℕ) < 625080 ∧ (625080 : ℕ) < 54381960 ∧
    (4 / (5209 : ℚ)) = 1/1305 + 1/625080 + 1/54381960 := by norm_num

example : (285 : ℕ) < 33870 ∧ (33870 : ℕ) < 214510 ∧
    (4 / (1129 : ℚ)) = 1/285 + 1/33870 + 1/214510 := by norm_num

example : (1713 : ℕ) < 1067196 ∧ (1067196 : ℕ) < 609368916 ∧
    (4 / (6841 : ℚ)) = 1/1713 + 1/1067196 + 1/609368916 := by norm_num

#print axioms fixed_first_eleven_of_nine_dvd_iff
#print axioms residual840_third_candidate_of_nine_dvd_iff

-- The new residue 6 and residue 2 split constructions, respectively.
example : (765 : ℕ) < 213430 ∧ (213430 : ℕ) < 32654790 ∧
    (4 / (3049 : ℚ)) = 1/765 + 1/213430 + 1/32654790 := by norm_num

example : (1053 : ℕ) < 680562 ∧ (680562 : ℕ) < 983034 ∧
    (4 / (4201 : ℚ)) = 1/1053 + 1/680562 + 1/983034 := by norm_num

#print axioms fixed_first_eleven_of_numerator_prime_residues
#print axioms fixed_first_eleven_of_same_primitive_residue

example : (36543 : ℕ) < 485560896 ∧ (485560896 : ℕ) < 307536953187776 ∧
    (4 / (146161 : ℚ)) = 1/36543 + 1/485560896 + 1/307536953187776 := by norm_num

example : (11163 : ℕ) < 45302504 ∧ (45302504 : ℕ) < 370089881834712 ∧
    (4 / (44641 : ℚ)) = 1/11163 + 1/45302504 + 1/370089881834712 := by norm_num

#print axioms fixed_first_eleven_of_distinct_square_factor
#print axioms fixed_first_eleven_of_three_primitive_products

example : (6123 : ℕ) < 14003132 ∧ (14003132 : ℕ) < 507344244 ∧
    (4 / (24481 : ℚ)) = 1/6123 + 1/14003132 + 1/507344244 := by norm_num

example : (242853 : ℕ) < 23968348274 ∧ (23968348274 : ℕ) < 203801872602 ∧
    (4 / (971401 : ℚ)) = 1/242853 + 1/23968348274 + 1/203801872602 := by norm_num

#print axioms fixed_first_eleven_requires_nonsquare_factor
#print axioms eleven_thin_allocations_no_sum
#print axioms eleven_allocation_block_products
#print axioms eleven_allocation_perm
#print axioms eleven_allocation_of_mul_dvd
#print axioms eleven_allocation_residue_reduce
#print axioms eleven_thin_divisor_pair_no_sum

#print axioms ErdosStraus.eleven_filtered_prod_mod
#print axioms ErdosStraus.eleven_mixed_thin_full_product_no_sum
#print axioms ErdosStraus.fixed_first_eleven_mixed_thin_no_completion

set_option maxRecDepth 4096 in
/-- The first denominator 102 cannot be completed for p = 397. -/
example : ¬ (∃ y z : ℕ, 102 < y ∧ y < z ∧
    4 / (397 : ℚ) = 1 / (102 : ℚ) + 1 / (y : ℚ) + 1 / (z : ℚ)) := by
  apply ErdosStraus.fixed_first_eleven_mixed_thin_no_completion
  · decide
  · decide
  · decide
  · have h1 := Nat.perm_primeFactorsList_mul (a := 3) (b := 2*17)
        (by decide) (by decide)
    have h2 := Nat.perm_primeFactorsList_mul (a := 2) (b := 17)
        (by decide) (by decide)
    have h := h1.trans ((List.Perm.refl _).append h2)
    rw [Nat.primeFactorsList_prime (by decide : Nat.Prime 3),
        Nat.primeFactorsList_prime (by decide : Nat.Prime 2),
        Nat.primeFactorsList_prime (by decide : Nat.Prime 17)] at h
    exact (h.map (· % 11)).filter (· != 1)

#print axioms ErdosStraus.fixed_first_eleven_homogeneous_thin_completion
#print axioms ErdosStraus.fixed_first_eleven_thin_completion_iff

/-- Concrete witness from the filtered-pattern split for p = 37. -/
example : (12 : ℕ) < 42 ∧ (42 : ℕ) < 1036 ∧
    4 / (37 : ℚ) = 1/12 + 1/42 + 1/1036 := by norm_num

/-- Concrete witness from the filtered-pattern split for p = 3457. -/
example : (867 : ℕ) < 272476 ∧ (272476 : ℕ) < 48039426132 ∧
    4 / (3457 : ℚ) = 1/867 + 1/272476 + 1/48039426132 := by norm_num

#print axioms ErdosStraus.eleven_short_thin_full_product_no_sum
#print axioms ErdosStraus.fixed_first_eleven_short_thin_no_completion

/-- The fixed first denominator 6 fails for p = 13. -/
example : ¬ (∃ y z : ℕ, 6 < y ∧ y < z ∧
    4 / (13 : ℚ) = 1 / (6 : ℚ) + 1 / (y : ℚ) + 1 / (z : ℚ)) := by
  apply ErdosStraus.fixed_first_eleven_short_thin_no_completion
  · decide
  · decide
  · decide
  · left
    have h := Nat.perm_primeFactorsList_mul (a := 3) (b := 2)
      (by decide) (by decide)
    rw [Nat.primeFactorsList_prime (by decide : Nat.Prime 3),
        Nat.primeFactorsList_prime (by decide : Nat.Prime 2)] at h
    exact (h.map (· % 11)).filter (· != 1)

set_option maxRecDepth 4096 in
/-- The fixed first denominator 51 fails for p = 193. -/
example : ¬ (∃ y z : ℕ, 51 < y ∧ y < z ∧
    4 / (193 : ℚ) = 1 / (51 : ℚ) + 1 / (y : ℚ) + 1 / (z : ℚ)) := by
  apply ErdosStraus.fixed_first_eleven_short_thin_no_completion
  · decide
  · decide
  · decide
  · right
    have h := Nat.perm_primeFactorsList_mul (a := 3) (b := 17)
      (by decide) (by decide)
    rw [Nat.primeFactorsList_prime (by decide : Nat.Prime 3),
        Nat.primeFactorsList_prime (by decide : Nat.Prime 17)] at h
    exact (h.map (· % 11)).filter (· != 1)

#print axioms ErdosStraus.eleven_short_obstructions_table
#print axioms ErdosStraus.eleven_short_divisor_pair_no_sum
#print axioms ErdosStraus.fixed_first_eleven_short_no_completion

/-- The fixed first denominator 7 fails for p = 17. -/
example : ¬ (∃ y z : ℕ, 7 < y ∧ y < z ∧
    4 / (17 : ℚ) = 1 / (7 : ℚ) + 1 / (y : ℚ) + 1 / (z : ℚ)) := by
  apply ErdosStraus.fixed_first_eleven_short_no_completion (l := [7])
  · decide
  · decide
  · decide
  · rw [Nat.primeFactorsList_prime (by decide : Nat.Prime 7)]
    decide
  · decide

#print axioms ErdosStraus.fixed_first_eleven_of_divisor_pair
#print axioms ErdosStraus.fixed_first_eleven_divisor_pair_iff

-- The witness (4, 106) for p = 53 has gcd 2.
example : ∃ y z : ℕ, 16 < y ∧ y < z ∧
    4 / (53 : ℚ) = 1 / 16 + 1 / (y : ℚ) + 1 / (z : ℚ) :=
  ErdosStraus.fixed_first_eleven_of_divisor_pair (r := 4) (s := 106)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

#print axioms ErdosStraus.fixed_first_eleven_of_reserved_three_triple
#print axioms ErdosStraus.fixed_first_eleven_of_quotient_factor_triple
#print axioms ErdosStraus.fixed_first_eleven_of_quotient_residue_triple

-- For p = 613, the quotient 52 = 2·2·13 supplies all three residues.
set_option maxRecDepth 2048 in
example : ∃ y z : ℕ, 156 < y ∧ y < z ∧
    4 / (613 : ℚ) = 1 / (156 : ℚ) + 1 / (y : ℚ) + 1 / (z : ℚ) := by
  exact ErdosStraus.fixed_first_eleven_of_reserved_three_triple (u := 2) (v := 2) (w := 13)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (Or.inl rfl)

#print axioms ErdosStraus.fixed_first_eleven_of_reserved_three_mixed_pair
#print axioms ErdosStraus.fixed_first_eleven_of_quotient_residue_mixed_pair

-- For p = 61, x = 18 and x/3 = 2·3. One factor 3 is reserved.
set_option maxRecDepth 2048 in
example : ∃ y z : ℕ, 18 < y ∧ y < z ∧
    4 / (61 : ℚ) = 1 / 18 + 1 / (y : ℚ) + 1 / (z : ℚ) := by
  exact ErdosStraus.fixed_first_eleven_of_quotient_residue_mixed_pair
    (A := 3) (Q := 2) (by decide) (by decide) (by decide) (by decide)
    (by
      have h := Nat.perm_primeFactorsList_mul (a := 3) (b := 2) (by decide) (by decide)
      rw [Nat.primeFactorsList_prime (by decide : Nat.Prime 3),
        Nat.primeFactorsList_prime (by decide : Nat.Prime 2)] at h
      exact ((h.map (· % 11)).symm).subperm)
    (Or.inl rfl) (Or.inl rfl)

#print axioms ErdosStraus.eleven_filtered_factor_residues_perm
#print axioms ErdosStraus.eleven_filtered_factor_residue_three_count


-- 414 = 2 * 3 * 3 * 23: residue 1 disappears, while one 3 remains in 414 / 3.
example :
    List.Perm (((Nat.primeFactorsList 414).map (· % 11)).filter (· != 1)) [3, 2, 3] := by
  apply (ErdosStraus.eleven_filtered_factor_residues_perm (x := 414)
    (by decide) (by decide)).trans
  have h6 := Nat.perm_primeFactorsList_mul (a := 2) (b := 3) (by decide) (by decide)
  rw [Nat.primeFactorsList_prime (by decide : Nat.Prime 2),
    Nat.primeFactorsList_prime (by decide : Nat.Prime 3)] at h6
  have h138 := Nat.perm_primeFactorsList_mul (a := 6) (b := 23) (by decide) (by decide)
  rw [Nat.primeFactorsList_prime (by decide : Nat.Prime 23)] at h138
  have h : List.Perm (Nat.primeFactorsList 138) [2,3,23] :=
    h138.trans (h6.append_right _)
  exact List.Perm.cons 3 ((h.map (· % 11)).filter (· != 1))

#print axioms ErdosStraus.eleven_all_square_full_product_no_sum
#print axioms ErdosStraus.fixed_first_eleven_all_square_no_completion

-- At p = 97, the candidate x = 27 has three factors of residue 3.
example : ¬ (∃ y z : ℕ, 27 < y ∧ y < z ∧
    4 / (97 : ℚ) = 1 / 27 + 1 / (y : ℚ) + 1 / (z : ℚ)) := by
  apply ErdosStraus.fixed_first_eleven_all_square_no_completion
    (by decide) (by decide) (by decide)
  intro q hq
  have h3 : Nat.Prime 3 := by decide
  have h9 := Nat.perm_primeFactorsList_mul (a := 3) (b := 3) (by decide) (by decide)
  have h9' : (Nat.primeFactorsList 9).Perm [3,3] := by
    simpa only [Nat.primeFactorsList_prime h3, List.singleton_append] using h9
  have h27 := Nat.perm_primeFactorsList_mul (a := 3) (b := 9) (by decide) (by decide)
  have h27' : (Nat.primeFactorsList 27).Perm (3 :: Nat.primeFactorsList 9) := by
    simpa only [Nat.primeFactorsList_prime h3, List.singleton_append] using h27
  have hq : q ∈ ([3,3,3] : List ℕ) := (h27'.trans (List.Perm.cons 3 h9')).mem_iff.mp hq
  have hq' : q = 3 := by simpa using hq
  subst q
  exact Or.inr (Or.inl rfl)

#print axioms ErdosStraus.fixed_first_eleven_quotient_all_square_no_completion

#print axioms ErdosStraus.eleven_allocation_mul_dvd_prod
#print axioms ErdosStraus.eleven_prime_factor_allocation_iff
#print axioms ErdosStraus.fixed_first_eleven_allocation_iff

-- Pair (2, 9) is available from [2, 3, 3]; pair (9, 9) is not.
example : (2,9) ∈ ErdosStraus.elevenAllocationProducts [2,3,3] := by decide
example : (9,9) ∉ ErdosStraus.elevenAllocationProducts [2,3,3] := by decide

-- At p = 61, a finite factor-allocation check certifies x = 18.
example : ∃ y z : ℕ, 18 < y ∧ y < z ∧
    4 / (61 : ℚ) = 1 / 18 + 1 / (y : ℚ) + 1 / (z : ℚ) := by
  apply (ErdosStraus.fixed_first_eleven_allocation_iff
    (by decide) (by decide) (by decide)).mpr
  rw [List.any_eq_true]
  have h9 := Nat.perm_primeFactorsList_mul (a := 3) (b := 3) (by decide) (by decide)
  have h9' : (Nat.primeFactorsList 9).Perm [3,3] := by
    simpa only [Nat.primeFactorsList_prime (by decide : Nat.Prime 3),
      List.singleton_append] using h9
  have h18 := Nat.perm_primeFactorsList_mul (a := 2) (b := 9) (by decide) (by decide)
  have h18' : (Nat.primeFactorsList 18).Perm [2,3,3] := by
    apply List.Perm.trans _ (List.Perm.cons 2 h9')
    simpa only [Nat.primeFactorsList_prime (by decide : Nat.Prime 2),
      List.singleton_append] using h18
  have h1098 := Nat.perm_primeFactorsList_mul (a := 61) (b := 18) (by decide) (by decide)
  have hf : (Nat.primeFactorsList (61 * 18)).Perm [61,2,3,3] := by
    apply List.Perm.trans _ (List.Perm.cons 61 h18')
    simpa only [Nat.primeFactorsList_prime (by decide : Nat.Prime 61),
      List.singleton_append] using h1098
  exact ⟨(2,9),(ErdosStraus.eleven_allocation_perm hf).mem_iff.mpr (by decide),by decide⟩

#print axioms ErdosStraus.eleven_allocation_residue_lift
#print axioms ErdosStraus.fixed_first_eleven_filtered_allocation_iff

-- 23 is discarded (residue 1); the second 3 is still necessary for 9.
example : (((( [23,2,3,3] : List ℕ).map (· % 11)).filter (· != 1))) = [2,3,3] := by decide
example : (2,9) ∈ ErdosStraus.elevenAllocationProducts [2,3,3] := by decide
example : (2,9) ∉ ErdosStraus.elevenAllocationProducts [2,3] := by decide

#print axioms ErdosStraus.mem_elevenAllocationStates
#print axioms ErdosStraus.elevenAllocationStates_card_le
#print axioms ErdosStraus.fixed_first_eleven_states_iff

-- Repeating a factor is not the same as repeating a reachable state.
example : (2,9) ∈ ErdosStraus.elevenAllocationStates [2,3,3] := by decide
example : (2,9) ∉ ErdosStraus.elevenAllocationStates [2,3] := by decide
example : ∃ w ∈ ErdosStraus.elevenAllocationStates [2,3,3,6],
    (11 : ℕ) ∣ w.1 + w.2 := by
  exact ⟨(2,9), by decide, by decide⟩
example : ∀ w ∈ ErdosStraus.elevenAllocationStates [3,3,3,9],
    ¬ (11 : ℕ) ∣ w.1 + w.2 := by
  intro ⟨r,s⟩ h hsum
  have : (r,s) ∈ ErdosStraus.elevenAllocationStates [3,3,3,9] ∧
      (11 : ℕ) ∣ r + s := ⟨h,hsum⟩
  -- Check the actual finite set, not an unbounded existential.
  have hnone : (ErdosStraus.elevenAllocationStates [3,3,3,9]).filter
      (fun w => (11 : ℕ) ∣ w.1 + w.2) = ∅ := by decide
  have hmem : (r,s) ∈ (ErdosStraus.elevenAllocationStates [3,3,3,9]).filter
      (fun w => (11 : ℕ) ∣ w.1 + w.2) := Finset.mem_filter.mpr this
  rw [hnone] at hmem
  simp only [Finset.not_mem_empty] at hmem

#print axioms ErdosStraus.mem_elevenAllocationRatios
#print axioms ErdosStraus.elevenAllocationRatios_card_le
#print axioms ErdosStraus.fixed_first_eleven_ratios_iff
#print axioms ErdosStraus.fixed_first_eleven_ratios_card_le

-- Test the residue target against executable natural-number allocations.
private instance : Fact (Nat.Prime 11) := ⟨by decide⟩

private theorem elevenRatioFixture (l : List ℕ) (hl : ¬ 11 ∣ l.prod) :
    (-1 : ZMod 11) ∈ ErdosStraus.elevenAllocationRatios l ↔
    (ErdosStraus.elevenAllocationProducts l).any
      (fun w => decide (11 ∣ w.1+w.2)) = true := by
  rw [ErdosStraus.mem_elevenAllocationRatios, List.any_eq_true]
  have hn {r s : ℕ} (hm : (r,s) ∈ ErdosStraus.elevenAllocationProducts l) :
      (s : ZMod 11) ≠ 0 := by
    intro hz
    have hd := (ZMod.natCast_zmod_eq_zero_iff_dvd s 11).mp hz
    exact hl ((hd.trans (Nat.dvd_mul_left s r)).trans
      (ErdosStraus.eleven_allocation_mul_dvd_prod hm))
  constructor
  · rintro ⟨⟨r,s⟩, hm, he⟩
    have hr : (r : ZMod 11) = -(s : ZMod 11) := by
      simpa using (div_eq_iff (hn hm)).mp he
    refine ⟨(r,s), hm, decide_eq_true ?_⟩
    rw [← ZMod.natCast_zmod_eq_zero_iff_dvd, Nat.cast_add, hr, neg_add_cancel]
  · rintro ⟨⟨r,s⟩, hm, hd⟩
    have hz : (r : ZMod 11) + (s : ZMod 11) = 0 := by
      rw [← Nat.cast_add, ZMod.natCast_zmod_eq_zero_iff_dvd]
      exact of_decide_eq_true hd
    refine ⟨(r,s), hm, (div_eq_iff (hn hm)).mpr ?_⟩
    simpa using (eq_neg_of_add_eq_zero_left hz)

-- Exact shift-11 fixtures: 61 * 18 accepts, 97 * 27 does not.
example : (-1 : ZMod 11) ∈ ErdosStraus.elevenAllocationRatios [2,3,3,61] := by
  rw [elevenRatioFixture _ (by decide)]
  decide
example : (-1 : ZMod 11) ∉ ErdosStraus.elevenAllocationRatios [3,3,3,97] := by
  rw [elevenRatioFixture _ (by decide)]
  decide

#print axioms elevenFoldedRatios_eq_image
#print axioms mem_elevenFoldedRatios_neg_one
#print axioms elevenFoldedRatios_card_le
#print axioms fixed_first_eleven_folded_iff
#print axioms fixed_first_eleven_folded_card_le

example : (-1 : ZMod 11) ∈ ErdosStraus.elevenFoldedRatios [2,3,3,61] := by
  rw [mem_elevenFoldedRatios_neg_one, elevenRatioFixture _ (by decide)]
  decide
example : (-1 : ZMod 11) ∉ ErdosStraus.elevenFoldedRatios [3,3,3,97] := by
  rw [mem_elevenFoldedRatios_neg_one, elevenRatioFixture _ (by decide)]
  decide

#print axioms elevenFoldedRatios_short_sublist
#print axioms fixed_first_eleven_short_witness_iff

-- An exact ordered completion for the shift-11 choice x = 256.
example : (256 : ℕ) < 24312 ∧ (24312 : ℕ) < 777984 ∧
    (4 : ℚ) / 1013 = 1 / 256 + 1 / 24312 + 1 / 777984 := by
  norm_num

private def acceptsEleven (l : List ℕ) : Bool :=
  (elevenAllocationProducts l).any (fun w => decide (11 ∣ w.1 + w.2))

set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
/-- The general five-occurrence bound cannot be replaced by four: at the
shift-11 denominator 256 for 1013, its explicit factor list needs five. -/
theorem shift_eleven_1013_five_occurrences_sharp :
    (∃ w : List ℕ, w.Sublist (1013 * 256 : ℕ).primeFactorsList ∧ w.length = 5 ∧
      (-1 : ZMod 11) ∈ elevenFoldedRatios w) ∧
    ¬ (∃ w : List ℕ, w.Sublist (1013 * 256 : ℕ).primeFactorsList ∧ w.length ≤ 4 ∧
      (-1 : ZMod 11) ∈ elevenFoldedRatios w) := by
  have hp : (1013 : ℕ).Prime := by decide
  have hf : (1013 * 256 : ℕ).primeFactorsList = [2,2,2,2,2,2,2,2,1013] := by
    symm
    refine List.eq_of_perm_of_sorted (Nat.primeFactorsList_unique (by decide) ?_)
      (by decide) (Nat.primeFactorsList_sorted _)
    intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    have h : q = 2 ∨ q = 1013 := by tauto
    rcases h with rfl | rfl
    · exact Nat.prime_two
    · exact hp
  rw [hf]
  constructor
  · refine ⟨[2,2,2,2,2], List.mem_sublists.mp (by decide), rfl, ?_⟩
    rw [mem_elevenFoldedRatios_neg_one, elevenRatioFixture _ (by decide)]
    decide
  · rintro ⟨w, hw, hlen, ht⟩
    have hnone : ([2,2,2,2,2,2,2,2,1013] : List ℕ).sublists.any
        (fun l => decide (l.length ≤ 4) && (decide (¬ 11 ∣ l.prod) && acceptsEleven l)) = false := by decide
    have hn : ¬ 11 ∣ w.prod := by
      intro h
      exact (by decide : ¬ 11 ∣ ([2,2,2,2,2,2,2,2,1013] : List ℕ).prod)
        (h.trans hw.prod_dvd_prod)
    have ha : acceptsEleven w = true :=
      (elevenRatioFixture w hn).mp ((mem_elevenFoldedRatios_neg_one w).mp ht)
    have ht' : ([2,2,2,2,2,2,2,2,1013] : List ℕ).sublists.any
        (fun l => decide (l.length ≤ 4) && (decide (¬ 11 ∣ l.prod) && acceptsEleven l)) = true :=
      List.any_eq_true.mpr ⟨w, List.mem_sublists.mpr hw, by simp [hlen, hn, ha]⟩
    exact Bool.noConfusion (hnone.symm.trans ht')

#print axioms shift_eleven_1013_five_occurrences_sharp

-- The witness also gives an increasing Egyptian-fraction expansion.
example : (559561 : ℕ) % 840 = 121 ∧ 4 * (139893 : ℕ) = 559561 + 11 ∧
    (139893 : ℕ) < 7248553194 ∧ (7248553194 : ℕ) < 389858459042 ∧
    (4 : ℚ) / 559561 = 1 / 139893 + 1 / 7248553194 + 1 / 389858459042 := by
  norm_num

private def residualFixtureFactors : List ℕ := [3,13,17,211,559561]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
/-- Four prime-factor occurrences are necessary and sufficient at the shift-11
first denominator 139893 for the residual prime 559561. -/
theorem shift_eleven_559561_four_occurrences_sharp :
    (∃ w : List ℕ, w.Sublist (559561 * 139893 : ℕ).primeFactorsList ∧ w.length = 4 ∧
      (-1 : ZMod 11) ∈ elevenFoldedRatios w) ∧
    ¬ (∃ w : List ℕ, w.Sublist (559561 * 139893 : ℕ).primeFactorsList ∧ w.length ≤ 3 ∧
      (-1 : ZMod 11) ∈ elevenFoldedRatios w) := by
  have hf : (559561 * 139893 : ℕ).primeFactorsList = residualFixtureFactors := by
    symm
    refine List.eq_of_perm_of_sorted (Nat.primeFactorsList_unique (by decide) ?_)
      (by decide) (Nat.primeFactorsList_sorted _)
    intro q hq
    simp only [residualFixtureFactors, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl <;> norm_num
  rw [hf]
  constructor
  · refine ⟨[3,13,17,211], List.mem_sublists.mp (by decide), rfl, ?_⟩
    rw [mem_elevenFoldedRatios_neg_one, elevenRatioFixture _ (by decide)]
    decide
  · rintro ⟨w, hw, hlen, ht⟩
    have hnone : residualFixtureFactors.sublists.any
        (fun l => decide (l.length ≤ 3) && (decide (¬ 11 ∣ l.prod) && acceptsEleven l)) = false := by
      decide
    have hn : ¬ 11 ∣ w.prod := by
      intro h
      exact (by decide : ¬ 11 ∣ residualFixtureFactors.prod) (h.trans hw.prod_dvd_prod)
    have ha : acceptsEleven w = true :=
      (elevenRatioFixture w hn).mp ((mem_elevenFoldedRatios_neg_one w).mp ht)
    have ht' : residualFixtureFactors.sublists.any
        (fun l => decide (l.length ≤ 3) && (decide (¬ 11 ∣ l.prod) && acceptsEleven l)) = true :=
      List.any_eq_true.mpr ⟨w, List.mem_sublists.mpr hw, by simp [hlen, hn, ha]⟩
    exact Bool.noConfusion (hnone.symm.trans ht')

#print axioms shift_eleven_559561_four_occurrences_sharp

#print axioms elevenFoldedRatios_short_sublist_with_factor
#print axioms fixed_first_eleven_121_reserved_three_sublist

#print axioms elevenFoldedRatios_map_mod
#print axioms elevenFoldedRatios_perm
#print axioms elevenFoldedRatios_lift_residue_sublist
#print axioms elevenFoldedRatios_residue_witness_iff
#print axioms fixed_first_eleven_residue_witness_iff

-- The two occurrences of residue 2 lift to two distinct list positions,
-- even though both actual values differ from their common residue.
example : ∃ w : List ℕ, w.Sublist [13, 7, 79] ∧
    w.map (· % 11) = [2,2] ∧ w.length = 2 ∧
    elevenFoldedRatios w = elevenFoldedRatios [2,2] := by
  exact elevenFoldedRatios_lift_residue_sublist
    (l := [13, 7, 79]) (v := [2,2])
    (List.mem_sublists.mp (by decide))
