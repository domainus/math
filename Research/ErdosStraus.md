# Erdős–Straus research log

## 2026-11-25 · checked baseline

For an input n in the indicated family, the Lean proofs construct the following increasing witnesses:

| Family | Conditions | Denominators |
|---|---|---|
| n = 2k | k ≥ 2 | k, k + 1, k(k + 1) |
| n = 4k + 3 | a = k + 1, b = na | a, b + 1, b(b + 1) |
| n = 3k + 2 | k ≥ 1, a = k + 1 | a, n, na |
| n = 8k + 5 | a = k + 1 | 2a, na, 2na |

Multiplying the input and all three witnesses by the same positive integer preserves the identity and strict order. Thus every odd input n > 2 can be handled via any prime divisor with a valid expansion. An odd prime > 3 outside 1 mod 24 is in at least one of the checked odd families, and 3 is handled directly. Conversely, the full conjecture includes all primes in 1 mod 24. This is a reduction, not a solution.

Lean 4.19.0 and the pinned mathlib dependencies: clean `lake build`, followed by `lake env lean Audit/ErdosStraus.lean`. All seven results use only the standard Lean axioms printed by the audit. The code is an independent formalization of elementary, known methods.

## 2026-11-25 · classical sieve modulo 840

The following five families specialize Elsholtz–Tao, Proposition 1.9 and §10.
Each row lists the denominators in strictly increasing order.

| Family | Conditions | Denominators |
|---|---|---|
| n = 20k + 13 | c = k + 1, b = 3k + 2 | 5c, 5bc, 5bn |
| n = 20k + 17 | c = k + 1, b = 7k + 6 | 5c, 5bc, 5bn |
| n = 7k + 3 | k ≥ 1, b = 2k + 1 | b, 2n, 2bn |
| n = 7k + 5 | k ≥ 2, b = k + 1 | 2b, 2n, bn |
| n = 7k + 6 | k ≥ 1, b = k + 1 | 2b, 2n, 2bn |

A prime congruent to 1 modulo 24 is at least 25, so the lower bounds in
the last three rows do not exclude any eligible primes. Such a prime is
coprime to 5 and 7. Among the 24 residues modulo 840 meeting these
conditions, the five new families cover 18. The Lean kernel checks the
finite sieve table over all 840 residues using `decide`; combining it with
the prime reduction leaves exactly **1, 121, 169, 289, 361, 529** as the
candidate residues for this sieve.

This is a formalization of known mathematics, not a proof of the open
conjecture or a claim that primes in these classes lack expansions.

## Experiment selected after the modulo-840 sieve

Test divisor-based witness criteria on primes in the six residual classes.
Start by comparing positive solutions from Proposition 2.6 with the
strict-denominator target and checking how to handle ties. Track sample
coverage separately from universal theorems. Elsholtz–Tao, Proposition 1.6
and the discussion before Proposition 1.9, explain why a finite list of
polynomial formulas on congruence classes cannot finish the conjecture.

### Sources

- [Erdős Problems #242](https://www.erdosproblems.com/242).
- [Formal Conjectures: Erdős #242](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/ErdosProblems/242.lean), for the precise distinct-denominator statement.
- Serge E. Salez, [The Erdős–Straus conjecture: New modular equations and checking up to N = 10^17](https://arxiv.org/abs/1406.6307), for the modular sieve context and the distinction between finite verification and a universal proof.
- Christian Elsholtz and Terence Tao, [Counting the number of solutions to the Erdős–Straus equation on unit fractions](https://arxiv.org/abs/1107.1010), especially Propositions 1.6 and 1.9 and §10.

- K. Obláth, “Sur l’équation diophantienne 4/n = 1/x₁ + 1/x₂ + 1/x₃,” Mathesis 59 (1950), 308–316.
## 2026-11-25 · variable-divisor filter inside the six classes

The reusable Type II lemma takes positive integers with `a < b < c n`
and checks the relation `4 a b c d = c n + a + b`. It gives strictly
increasing denominators `abd, acdn, bcdn` by writing the three fractions
over the common denominator `abcd n`. This is the forward algebra of
Elsholtz–Tao's Type II parameterization; it does not assert that every
expansion admits these ordering conditions.

In the classical criterion attributed to Obláth, take a divisor
`q ≡ 3 mod 4` of `n + 1`, with `n ≡ 1 mod 4`. Set
`d = (q + 1)/4` and `b = (n + 1)/q`. Lean checks `1 < b < n`,
so `db, dn, dbn` are distinct and ordered. The divisor need not be prime.
For example, 20521 has remainder 361 modulo 840, but the divisor 31 of
20522 gives the expansion with denominators 5296, 164168, and 108679216.

The conjecture now reduces to primes in the same six classes for which
**no** divisor of `p + 1` is 3 modulo 4. This is not a resolution of
the remaining case. Next, test how much the filter actually covers on an
explicitly bounded sample, and investigate a different witness criterion
on the cases it misses.

## 2026-11-25 · positive certificates suffice on the remaining primes

A certificate with positive denominators normally need not be sorted or
distinct. On a prime `p ≡ 1 mod 4`, however, a repeated denominator
`a` would give `4/p = 2/a + 1/b` with `a,b > 0`. Both fractions are
positive, so `2a > p` and `4b > p`. Clearing fractions gives
`(2a − p)(4b − p) = p²`. The positive factor `4b − p` is 3 modulo 4,
but the only positive divisors of `p²` are `1, p, p²`, all 1 modulo 4.
Thus a repeated denominator is impossible, and the three witnesses can
be sorted. Each residual class modulo 840 is 1 modulo 4, so this gives an
equivalent reduction that accepts positive certificates directly.

This bridge does not cover another prime by itself. It removes the need
to prove strict order separately when importing positive witness formulas
or computational certificates for these residual primes.

## 2026-11-26 · three fixed-parameter Type II families

Set `a = d = 1` in the existing Type II identity and take
`c = 3, 5, 6` in turn. For `q = 4c − 1`, put
`n = qk + q − 4` and `b = ck + c − 1`. These choices give
`4bc = cn + 1 + b` with `1 < b < cn`, hence ordered denominators
`b, cn, bcn`. The corresponding sufficient conditions are
`n ≡ 7 mod 11`, `n ≡ 15 mod 19`, and `n ≡ 19 mod 23`. Lean
checks these families and the equivalence obtained by excluding them
after the modulo-840 and Obláth filters. This is a specialization of the
known Type II parametrization, not a novelty claim.

For instance, the prime 1129 is 289 modulo 840 and has
`1129 + 1 = 2 · 5 · 113`, with no divisor congruent to 3 modulo 4.
The modulo-11 rule gives the denominators 308, 3387, and 1043196.

**Bounded computation, not a Lean theorem.** A prime sieve through
1,000,000 yields 2,370 primes in the six residual classes. Of these, 876
pass the Obláth test, computed by scanning divisor pairs of `p + 1`
and cross-checking by prime factorization. Among the remaining 1,494,
319 satisfy at least one of the three new congruences, leaving 1,175
outside this particular sieve. The counts do not describe primes
without expansions and are not a proof beyond the stated bound.

## 2026-11-26 · variable shifted divisor and Salez certificates

The fixed Type II rules are special cases of a variable-divisor rule.
If a divisor `q ≥ 11` of `n + 4` is 3 modulo 4, let
`c = (q + 1)/4`, `k = (n + 4)/q`, and `b = ck − 1`. Then
`qb = cn + 1` and `4bc = cn + 1 + b`, with Lean checking the
strict inequalities required for the ordered Type II witness. The
first regression example here beyond the fixed rules is 3049, with
`q = 43` and denominators 780, 33539, and 26160420.

There is also an ordered witness for the `B = 1` case of
[Salez's (14b)](https://arxiv.org/abs/1406.6307), Proposition 3.
Given `3 ≤ f ≤ n`, positive `d,t`, and the identities
`4x = n + f`, `x = de`, and `e + 1 = ft`, take
`y = ndt` and `z = ey`. Since `nt ≥ ft = e + 1` and `e ≥ 2`,
the denominators satisfy `0 < x < y < z`. The last two fractions sum
to `f/(nx)`; adding `1/x` gives `4/n`. At 1009, values
`f = 3, x = 253, d = 23, e = 11, t = 4` give denominators
253, 92828, and 1021108. Lean now verifies that the conjecture is
equivalent to the remaining cases that lack both kinds of certificate
(and already passed through the modulo-840 and Obláth filters).

**Bounded computation, not a Lean theorem.** Of the 1,494 primes
remaining below 1,000,000 after Obláth, 863 do not match the
shifted-divisor rule. Trying Salez successively at `f = 3, 7, 11`
leaves 524, 349, and 217 respectively. For each fixed `f`, the search
checks divisor pairs of `x = (p + f)/4` for `e + 1` divisible by
`f`; every selected witness was checked with exact rational
arithmetic. This does not exhaust Salez certificates, much less all
possible expansions. The counts are not counterexamples.

## 2026-11-26 · variable Type II parameters

For the `d = 1` case of the Type II identity, choose positive `a`,
`q ≥ 2` with `q + 1 = 4ac`, and write `n + 4a² = qk`.
When `2a < ck`, put `b = ck − a`. Multiplying `b + a = ck`
by `q` gives `qb = cn + a` after cancellation. The hypotheses
imply `a < b`, and `2b ≤ qb = cn + a` then gives `b < cn`.
This checks the preconditions for the ordered denominators
`ab, acn, bcn` and gives another filter in the formal reduction.
This is an algebraic specialization of the existing Type II identity.

Lean checks two examples: `(n,a,c,q,k) = (2521,4,3,47,55)`
and `(66529,8,3,95,703)`, with denominators
`(644,30252,1217643)` and `(16808,1596696,419332287)`, respectively.
The latter uses a composite divisor `q = 95`.

**Bounded computation, separate from Lean.** In the previous sample,
extend the Salez search to `f = 15,19,…,327` with `f ≤ p`.
This finds witnesses for 215 of the last 217 enumerated primes;
2521 and 66529 are the two remaining cases. The witnesses from all
stages were checked with exact rational arithmetic. This is a small
test of the certificate pipeline, not a new computational record
or a universal proof. Lean checks the general theorems and the
two examples above, not the completeness of the sample enumeration.

## 2026-11-26 · exact factorization with the first denominator fixed

Fix positive integers `n, x` with `n < 4x`. Put `A = 4x − n`
and `B = nx`, without reducing the fraction. For positive `y, z`,
Lean proves the expansion is equivalent to
`(Ay − B)(Az − B) = B²` in the integers. The hypothesis `A > 0`
excludes the degenerate case where the factor equation is automatic.
To use the identity in a search, pick a positive divisor `u` of
`B²`, set `v = B²/u`, and check that `(u+B)/A` and `(v+B)/A`
are integers with `x < (u+B)/A < (v+B)/A`. Any expansion
yields positive factors, since each reciprocal in the remainder
is strictly less than their sum `A/B`.

The audit now checks four more ordered Type II examples from the
larger computational run: 3,842,281; 5,410,441; 25,569,769; and
86,083,321. Their explicit denominators are also checked independently
against the factor equation in Lean. This does not certify the entire
search range in Lean or settle the conjecture.

## 2026-11-26 · bounds for the first denominator

For an ordered solution, positivity gives `1/x < 4/n`, and the two
later fractions are strictly smaller than `1/x`, so `4/n < 3/x`.
Lean converts both inequalities to exact integer bounds
`n < 4x < 3n` and combines them with the factorization. This gives
a finite search: try only the first denominators in this interval,
and for each one try the divisors of `(nx)^2`.

For `n = 8803369`, Lean checks the ordered triple
`(2200869, 181085300330, 3293760527702370)` using the bounded
factorization theorem. Here `A = 107` and the factors are
`1065207649` and `352413001402225929`. The example certifies this
triple, not the result of searching all smaller choices of `x`.
## 2026-11-26 · one congruence for the reduced remainder

Reduce `(4x − n)/(nx)` to `a/b` with `a, b > 0` and
`gcd(a,b)=1`. An ordered expansion starting at `x` exists
if and only if some positive divisor `u` of `b²` satisfies
`u < b`, `a ∣ u+b`, and `ax < u+b`. The last inequality
enforces that the reconstructed second denominator exceeds `x`.

If `uv=b²`, then `b(v+b)=v(u+b)`. Since `a` and `b` are
coprime, divisibility of `u+b` by `a` implies divisibility of
`v+b` by `a`. Thus only the smaller divisor requires a
congruence test. Reducing the remainder also replaces the search
on `(nx)²` by one on `b²`. This is an exact search criterion,
not a guarantee that a divisor exists or a solution to the conjecture.

The audit exercises cancellation with `n=6`, `x=2`, and the
remainder `2/12=1/6`, and a nontrivial congruence with `n=13`,
`x=4`, and the remainder `3/52`.

### Exact test for the second candidate first denominator

For a prime `p` in one of the six residual classes modulo 840, take
`x = (p + 7) / 4`. An ordered expansion with this particular first
denominator exists **if and only if** `x` has a prime factor congruent
to 3, 5, or 6 modulo 7. See
[`Math/SecondCandidate.lean`](../Math/SecondCandidate.lean).

The remainder is `7/b` with `b = p*x`. Both `p` and `x` lie in the
nonzero square classes modulo 7. If every prime factor of `x` were a
square class as well, every divisor of `b²` would be in a square class,
whereas the divisor test requires residue `-b`, a nonsquare. Conversely
a prime factor `q` in one of the three nonsquare classes is odd, and `x`
is even. Write `b = 2*q*t`. For residues 3, 5 and 6 respectively, use the
divisor pairs `(t, 4*q²*t)`, `(4*t, q²*t)`, and `(2*t, 2*q²*t)`.
They have product `b²`, the smaller divisor is less than `b`, and its sum
with `b` is divisible by 7. Since `p > 7`, the remaining order bound is
automatic.

The audit includes `p = 66721`, `x = 16682`, and `q = 19` (residue 5),
with the explicit witness `(16682, 175743114, 1669559583)`. The equivalence
governs only the specified first denominator; failure does not rule out
other decompositions. It does not solve the conjecture.

### Search a divisor of the reduced denominator, not its square

When the reduced positive remainder is `a/b`, with `a*x < b`,
the ordered completion is equivalent to positive coprime integers
`r < s` with `r*s | b` and `a | r+s`. See
[`Math/SplitDivisor.lean`](../Math/SplitDivisor.lean).

Indeed, start with the smaller divisor `u` of `b²` and let
`g = gcd(u,b)`, `u = g*r`, `b = g*s`. The equality
`u*v = b²` and coprimality of `r,s` give `r | g`, so `r*s | b`.
The congruence `a | u+b = g*(r+s)` simplifies since `a` is coprime
to `b` and hence to `g`. Conversely, for `b = r*s*t`, take
`u = r²*t` and `v = s²*t`. The order bound is automatic because
`u > 0` and `a*x < b`. The audit exercises this rule at the third
candidate for `p = 559561`. This result does not settle the conjecture.

### Exact test for the fourth candidate first denominator

For a prime `p` in one of the six residual classes modulo 840 and
`x = (p + 15) / 4`, there is an ordered completion at `x` if and only if
`x` has a prime factor `q` with residue 7, 11, 13, or 14 modulo 15.
See [`Math/FourthCandidate.lean`](../Math/FourthCandidate.lean).

Here `x` is even, `p ≡ 1 or 4 (mod 15)`, and `b = p*x ≡ 4 (mod 15)`.
For the four residues of `q` in the order listed, the coprime split
`(r,s)` can be `(1,2*q)`, `(1,b/q)`, `(2,q)`, or `(1,q)`.
Conversely, without such a prime factor of `x`, all prime factors of
`b` lie in `{1,2,4,8}` modulo 15. This set is closed under multiplication
and disjoint from its negative, so no divisors `r,s` can sum to zero
modulo 15. The audit verifies the example
`4/2689 = 1/676 + 1/139828 + 1/908882`. As with the second candidate,
the criterion does not apply to other choices of first denominator.

### A sufficient test for the third candidate first denominator

For a prime `p` in one of the six residual classes modulo 840, put
`x = (p + 11) / 4`. If `x` has a prime factor `q` congruent to
7, 8, or 10 modulo 11, then there is an ordered completion at `x`.
See [`Math/ThirdCandidate.lean`](../Math/ThirdCandidate.lean).

The classes imply `3 | x`; as `p > 11`, the remainder `11/(p*x)`
is reduced. For the three residues use the coprime splits
`(1,3*q)`, `(3,q)`, and `(1,q)`, respectively. The audit includes
one example per residue. This is sufficient, not necessary: more than
one prime factor (or a higher power) can contribute to a completion.

### Exact third-candidate test when the first denominator is a multiple of nine

In the branch `9 | x`, the third candidate admits an ordered completion
if and only if some prime factor of `x` has a nonzero nonsquare residue
modulo 11: one of 2, 6, 7, 8, or 10. The first two classes use the
coprime pairs `(9,q)` (reordered if necessary) and `(1,9*q)`; the other
three use the earlier sufficient test. If all prime factors of `x`
are squares modulo 11, then so are `x`, `p ≡ 4*x (mod 11)`, and all
positive divisors of `p*x`. Two nonzero squares cannot sum to zero
modulo 11. Thus the split criterion rules out completion at this `x`.

The audit checks concrete decompositions for `p = 3049` and `p = 4201`.
This is a classification of a specified first denominator under
`9 | x`, not a proof of the conjecture. For related public analysis of
the modulo-11 ratio method, see the
[Type-II corridor writeup](https://github.com/nightwarelabz/centl/blob/main/research/erdos-straus/STRONG-ES-Q11-EXACT-FILTER.md)
and its
[Type-I companion](https://github.com/nightwarelabz/centl/blob/main/research/erdos-straus/Q11-TYPE-I-COMPANION.md).

### Two third-candidate completions using the prime p

The additional factor `p` in `p*x` can change what is attainable.
When `3 | x` and a prime `q | x` has residue 2 with `p ≡ 4 (mod 11)`,
the split `(3,p*q)` works. When `q` has residue 6 with
`p ≡ 3 (mod 11)`, use `(1,3*p*q)`. Both products divide `p*x`.
These conditions cover `x = 3*q*t*m` with `m ≡ 1 (mod 11)` and
`q,t` both of residue 2 or both of residue 6. They allow `q = t`.
The audit checks the cases at `p = 146161` and `p = 44641`.
The [Type-I companion](https://github.com/nightwarelabz/centl/blob/main/research/erdos-straus/Q11-TYPE-I-COMPANION.md)
discusses the related use of `p` in the modulo-11 ratio test.
These are sufficient cases, not an unrestricted third-candidate test.

### Further constructive third-candidate cases

Assume `3 | x`. A prime `a | x`, distinct from 3, in a nonidentity
square class and a prime `q | x` in class 2 or 6 yield one of these
coprime pairs (sort the two entries before applying the split test):

| a modulo 11 | q modulo 11 = 2 | q modulo 11 = 6 |
| --- | --- | --- |
| 3 | `(q,3*a)` | `(1,3*a*q)` |
| 4 | `(3,a*q)` | `(a,3*q)` |
| 5 | `(1,a*q)` | `(q,a)` |
| 9 | `(q,a)` | `(1,a*q)` |

Also, positive products `a,b` of selected class-2 and class-6
prime occurrences, respectively, can encode three occurrences using
the four residue pairs `(1,7), (2,3), (4,6), (8,1)`. The Lean lemma
takes those residues, `gcd(a,3*b) = 1`, and `3*a*b | x` as hypotheses.
The split is `(a,3*b)`, reordered if necessary. This is the explicit
witness step, not the general factor-selection lemma or a necessity
proof. The audit includes `p = 24481` and `p = 971401`.

### Two necessary-condition proof steps for the third candidate

The obstruction from square residues does not use `9 | x`. An ordered
completion at `x=(p+11)/4` requires a prime factor of `x` in one of
the five nonzero nonsquare classes modulo 11. This is now a separate
Lean theorem, reused in the branch where the condition is sufficient.

A second lemma checks the finite allocation step for the exceptional
nonidentity residue lists `[3,2,2]`, `[3,6,6]`, and `[3,2,6]`. For
each list entry, allow assignment to the first product, the second
product, or neither; none of the resulting pairs sums to zero modulo 11.
It enumerates only 27 assignments per specified list, a finite Lean
proof. Connecting these lists to every arithmetic split in the
corresponding failure cases still requires a factorization argument.

## 2026-11-30 · from divisor pairs to allocations

For positive (n), if (rsmid n), write (n=rst). The prime-factor list of (n) is a permutation of the concatenated prime-factor lists of (r,s,t), preserving multiplicity. Lean now checks that the allocation enumeration is invariant up to permutation and that the three consecutive blocks can realize ((r,s)), using the factors of (t) in neither bucket.

This proves that every product-divisor pair occurs in the raw enumeration. To apply the thin modulo-11 obstructions to actual denominator splits, the remaining steps are to project the enumeration to residues and justify dropping the identity factors, as well as accounting for the numerator prime. This is not a proof of the conjecture.

## 2026-12-01 · from prime factors to residues

Lean checks that every allocation of a list of factors has a componentwise
congruent allocation modulo 11 after reducing the factors and deleting
occurrences of residue 1. The induction handles assigning the head to
either product or leaving it unused, without discarding repeated factors
of any other residue.

Consequently, if the reduced prime-factor list of a positive integer
is a permutation of one of the three thin lists above, no product-divisor
pair `r*s ∣ n` has `11 ∣ r+s`. This is a statement about actual divisor
pairs, not just the finite list computation. To apply it to the entire
third-candidate split, one still needs to connect the numerator prime
and account for all ways it can enter the split. We have not established
the full third-candidate criterion or solved the conjecture.

## 2026-12-02 · one mixed pattern obstructs the full split

If the prime factors of `x`, reduced modulo 11 with residue-1
occurrences omitted, form the multiset `[3,2,6]`, then their product
is 3 modulo 11. From `p + 11 = 4*x`, the numerator prime `p` is
1 modulo 11 and adds no new nonidentity entry to the factor list for
`p*x`. The preceding obstruction therefore applies to the full
product: no pair `r,s` has both `r*s ∣ p*x` and `11 ∣ r+s`.
For prime `p > 11`, the coprime split equivalence now rules out any
ordered completion starting at `x` for this pattern.

For example, the audit checks `p = 397` and `x = 102 = 3*2*17`. This rules out one choice of first denominator,
not other choices for that prime. In the other two thin patterns,
`p` contributes a nonidentity residue; their full split remains to
be classified. The conjecture remains open.

## 2026-12-03 · classification within the three thin patterns

For prime `p > 11` and `p + 11 = 4*x`, Lean now classifies the
third candidate on the three filtered lists `[3,2,2]`, `[3,6,6]`,
and `[3,2,6]` (up to permutation). The first two admit an ordered
completion; the mixed pattern does not.

For the first two lists choose actual prime divisors `a,q` of `x`
with residues `3,2` or `3,6`, respectively. These primes are distinct
and their product divides `x`. With repeated residue 2, `x ≡ 1` and
`p ≡ 4` modulo 11; `(p*q,a)` is a coprime split of a divisor of
`p*x` with residues `(8,3)`. With repeated residue 6, `x ≡ 9` and
`p ≡ 3`; `(1,p*a*q)` works, with residues `(1,10)`.
The audit includes examples for both success cases and the previously
checked mixed failure. This classification does not cover arbitrary
filtered lists, rule out other first denominators, or solve the conjecture.

## 2026-12-04 · two shorter lists rule out the third candidate

For prime `p > 11` and `p + 11 = 4*x`, Lean now rules out an ordered
completion starting at `x` when the prime factor residues of `x` modulo
11, with 1 omitted, form `[3,2]` or `[3,6]` up to permutation.
The two products give `x ≡ 6` or `x ≡ 7` modulo 11, hence
`p ≡ 2` or `p ≡ 6`. The filtered lists for the full product `p*x`
are therefore `[3,2,2]` and `[3,6,6]`, respectively. The existing
divisor-pair obstruction applies to the full product in each case:
no product-divisor pair has sum divisible by 11.

The audit checks `(p,x) = (13,6)` and `(193,51)`. This concerns only
the choice `x = (p+11)/4`; it does not rule out other first denominators
or solve the conjecture.

## 2026-12-05 · a table of 25 short residue obstructions

For prime `p > 11` and `p + 11 = 4*x`, consider the prime factor
residues of `x` modulo 11 with residue 1 omitted. Lean now checks a
single obstruction table consisting of 25 lists, up to permutation:
one empty list, seven singleton lists, and seventeen two-element lists.

For each listed pattern, append the residue of `p` computed from
four times the residue product, omitting it if it equals 1. Lean
checks by reduction that allocating each occurrence to either divisor
or to neither never gives a sum divisible by 11. The transfer theorems
apply this to any actual pair with product dividing `p*x`, and hence
rule out an ordered completion starting at `x`. Multiplicities are
preserved; the test does not require the two divisors to be coprime
to exclude a pair. The audit includes `(p,x) = (17,7)`.

A pattern outside this table was not certified to complete by this table.
Other first denominators and the full conjecture remain open here.

## 2026-12-06 · canceling the gcd of a divisor pair

For prime `p > 11` and `p + 11 = 4*x`, a completion starting at
`x` is equivalent to a positive pair `r,s` with `r*s ∣ p*x`
and `11 ∣ r+s`, with no coprimality restriction on the pair.
The gcd can be canceled modulo 11:
since 11 divides neither `p` nor `x`, it cannot divide the gcd.
Dividing both entries by their gcd preserves the product divisibility
and the sum condition and produces a coprime pair. The previous ordered
split theorem then applies. The audit tests the non-coprime witness
`(4,106)` for `p = 53` and `x = 16`.

This simplifies lifting signed prime-factor allocations to actual
witnesses. The constructive residue tables and the five-factor
argument are not formalized here. The conjecture remains open.

## 2026-12-07 · three quotient-factor occurrences

Let `p > 11` be prime, `p + 11 = 4*x`, and `3 | x`. If three prime-factor
occurrences of `x/3` all have residues in `{2,6}` modulo 11, they give a
completion at `x`. Label them `u,v,w` in residue order. For `(2,2,2)`,
`(2,2,6)`, `(2,6,6)`, and `(6,6,6)`, respectively, use divisor pairs
`(u*v*w,3)`, `(u*v,3*w)`, `(u,3*v*w)`, and `(1,3*u*v*w)`.
Their product divides `x` and each pair sums to zero modulo 11. The
divisor-pair theorem handles any common factor.

Lean checks the four pairs, transfers product divisibility from a selected
subpermutation of factors, and lifts a residue subpermutation to actual
factor occurrences without losing multiplicities. The audit includes
`p = 613`, `x = 156`, and the quotient factors `2,2,13`. This is a
sufficient condition for one first denominator, not a classification of
the remaining cases or a proof of the conjecture.

## 2026-12-08 · mixed quotient-factor pairs

Let `p > 11` be prime, `p + 11 = 4*x`, and `3 | x`. A pair of
prime-factor occurrences of `x/3` completes the expansion starting at
`x` if one lies in `{3,4,5,9}` and the other in `{2,6}` modulo 11.
For the eight ordered residue combinations, the proof constructs
positive pairs whose product divides `3*a*q` and whose sum is
divisible by 11. Reserving a factor 3 before selecting occurrences
keeps the divisibility argument valid even when the quotient itself
contributes a factor 3.

The audit checks the result for `p = 61`, `x = 18`, and `x/3 = 2*3`.
This is a sufficient condition for the fixed candidate only. A full
classification of the remaining quotient patterns is not proved here,
and the Erdős–Straus conjecture remains open.

## 2026-12-09 · reserving one factor of 3

For positive `x` divisible by 3, take the list of prime-factor occurrences,
reduce each modulo 11, and delete residue 1. Lean proves that the result
is a permutation of one leading 3 followed by the list obtained by applying
the same operation to `x/3`. In particular the number of 3 residues drops
by exactly one, not to zero. The audit tests `x = 414 = 2*3*3*23`: the 23
is discarded as residue 1, but the second 3 is retained.

This connects the full list to the quotient patterns without treating
repeated residues as a set. It does not classify divisor pairs or prove
that any particular remaining prime has a completion.

## 2026-12-10 · the all-square obstruction

Let `p > 11` be prime and `p + 11 = 4*x`. If every prime factor of
`x` is a nonzero square modulo 11, then so is `x` itself. Since 4 is
a square and `p ≡ 4*x (mod 11)`, the extra prime `p` also has a square
residue. Therefore any pair with `r*s | p*x` has two nonzero square
residues. No two residues from {1, 3, 4, 5, 9} add to zero modulo 11.

This reformulates the existing nonsquare necessity condition in list form.
Lean checks the raw obstruction over the full product `p*x` and transfers
it via the divisor-pair equivalence to rule out the specified first
denominator. The audit tests `p = 97` and `x = 27`. This says nothing
about other first denominators, and the conjecture remains open.

## 2026-12-11 · the quotient-list obstruction

If 3 divides `x = (p+11)/4`, reserve one factor of 3 and discard
residues of 1 from the remaining factor list. If all surviving residues
are nonzero squares modulo 11, then every factor of `x` is in a square
class: both the reserved factor and the discarded factors are squares.
Thus the same first-denominator obstruction applies directly in the
quotient-list representation used by the constructive rules. This is
a reformulation for that branch, not a new obstruction or a solution.
## 2026-12-12 · an exact finite allocation test

Each prime-factor occurrence of the full product `p*x` may be assigned
to the left bucket, the right bucket, or neither. Lean now checks both
directions: every resulting pair has product dividing `p*x`, and every
divisor pair with this property arises from an allocation. A repeated
prime is available only as many times as it occurs, even when the two
buckets share that prime.

Consequently, for prime `p > 11` and `p + 11 = 4*x`, completion
starting with `x` is equivalent to the finite test that some bucket pair
has sum divisible by 11. The audit checks completion at `p = 61, x = 18`.
This is a decision procedure for one prescribed denominator, not a new
infinite family or a solution of Erdős–Straus. The current enumeration
has three choices per factor occurrence and is not optimized.

## 2026-12-13 · exact filtered-residue test

For the same prescribed denominator, the search can use the prime
factors of `p*x` reduced modulo 11, omitting every occurrence of residue
1. The earlier reduction represented each original assignment in that
list. The new lifting lemma proves the converse: every retained
assignment comes from real, disjoint factor occurrences, with the omitted
factors left unused. Consequently the filtered search is exact. Repeated
non-unit residues must remain separate list occurrences.

This removes three-way branches for factors congruent to 1. In the
worst case the enumeration still grows exponentially. Deduplicating the
reachable pairs after each step is a separate optimization not verified
here. The equivalence does not settle any other first denominator.

## 2026-12-14 · deduplicated reachable residues

Roll the three allocation choices forward in a finite set of pairs:
leave the current factor unused, multiply it into the first coordinate
modulo 11, or multiply it into the second. The proof of exactness shows
that a pair is in the set precisely when an original allocation has those
two residues. Set union merges duplicate pairs, but each factor occurrence
still has its own step. Both coordinates are below 11, so the set holds
at most 121 distinct pairs at every step, regardless of the list length.

Combined with the filtered-allocation criterion, this preserves the exact
test for the one prescribed first denominator satisfying `p + 11 = 4*x`.
For example, the audit checks a hit for `p = 61, x = 18` with retained
residues `[2,3,3,6]` and a miss for `p = 97, x = 27` with retained residues
`[3,3,3,9]`. A miss rules out this first denominator only. The state bound
does not account for factoring `p*x`, make a claim about the implementation's
runtime, or prove the conjecture.

### December 15: ten reachable ratios suffice for shift 11

Fix a prime `p > 11` and `4x = p + 11`. Neither `p` nor `x` is
divisible by 11. In particular, both products in every factor
allocation of `p*x` have nonzero residue. Replace a pair `(r,s)` by
`r/s` in the field modulo 11. For each factor `a`, the three
possibilities are to keep the ratio, multiply it by `a`, or divide it
by `a`. The initial ratio is 1; a sum of zero modulo 11 corresponds to
ratio -1. Lean checks the image of the allocation recursion, the
ten-state bound, and the exact correspondence to a completion with
this fixed first denominator. This is not a runtime benchmark or a
claim about any other denominator.

Next: see whether identifying inverse ratios can further reduce the
state set without losing either transition or the target.

### December 16: six inverse classes suffice for shift 11

Identify a nonzero ratio with its inverse, storing the member with the
smaller least nonnegative residue. The six representatives are
`1, 2, 3, 5, 7, 10`. Reversing a ratio swaps the multiply and divide
branches, so the two ratios have the same folded successors. Lean proves
that the folded recursion is exactly the image of the original ratio
recursion, even before excluding zero. The product condition excludes
zero for the size bound. The target `-1` is its own inverse, so this
compression preserves the exact yes/no test for `4x = p + 11`. The audit
retains the accepting and rejecting examples. This is a bound on the
number of distinct stored residues, not a bound on factoring time,
a coverage claim about other first denominators, or a solution of the
conjecture.

Next: test whether factors at steps that do not enlarge the reachable set
can be discarded to certify acceptance with a short sublist.

### December 17: five factor occurrences preserve the full shift-11 search

Process the factors from the tail of the list. Putting the next factor
on neither side preserves every reachable class. If a step adds no
class, discard that factor; otherwise keep it. Lean proves that this
retains a sublist with the same reachable set, and each retained factor
accounts for a strict increase in the number of classes. With one
initial state and at most six classes, at most five occurrences are
needed. Conversely, adding omitted factors cannot destroy any reachable
class. Thus the shift-11 completion exists exactly when a sublist of at
most five prime-factor occurrences reaches the target. Occurrences,
not distinct primes, are counted. The result assumes a factorization
and does not establish that this choice of first denominator always
works.

Next: test whether four occurrences suffice for reaching the target
in the residual prime classes, even when five are needed in general.

### December 18: five occurrences are necessary in one shift-11 example

The choice `p = 1013`, `x = 256` has an ordered completion, and the
factor list of `p*x` has eight copies of 2 and one copy of 1013.
Five copies of 2 reach `-1` modulo 11. The Lean audit certifies that
no sublist of at most four occurrences reaches the target, including
sublists containing 1013. This establishes sharpness of the general
five-occurrence bound for this fixed-denominator test, not the need
for five occurrences in every congruence class. The remaining
prime-class classification is separate.

### December 19: four occurrences are necessary in a residual example

For p = 559561 (congruent to 121 modulo 840), shift 11 fixes the
first denominator at x = 139893. Its factor allocation uses
51 = 3 × 17 and 2743 = 13 × 211; their sum is divisible by 11.
Lean checks the ordered completion with denominators 139893,
7248553194, and 389858459042. It also certifies that no sublist of
at most three occurrences of the prime factors of p*x accepts.
This shows that a three-occurrence bound cannot cover all accepting
examples in this residual class. It does not establish a four-occurrence
upper bound for the class or resolve the Erdős–Straus conjecture.

### December 20: retain the factor 3 in the finite search

Starting from a sublist of at most five occurrences that preserves
all folded ratio states, add back one marked factor if necessary.
Lean proves that the resulting sublist still preserves all folded
states and has length at most six. For the fixed shift-11 candidate
with p congruent to 121 modulo 840, Lean also proves that 3 is an
eligible marked factor: it divides x, so an actual occurrence belongs
to the prime-factor list of p*x.

An exploratory computation on the 3,003 multisets of at most six
nonzero residues containing 3 found that the target is unreachable
in 274, and reachable in 2,729. The smallest accepting sublist had
size one, two, three, or four in 1,001, 1,554, 146, and 28 cases
respectively. This finite computation is not part of the Lean audit.
The next step is a checked reduction to the finite residue cases and
a proof of the four-occurrence target bound, not of completion for
every prime in the class.

### December 21: the fixed-denominator search descends to residues

Lean proves that reducing inputs modulo 11 and rearranging their
order preserves the folded state set. An accepting residue sublist
can be lifted back to actual factor occurrences with exactly the same
length. In particular, repeated residues are not merged into a single
factor. Combining the lift with the existing five-occurrence bound
gives an equivalent residue-only test for completion at the prescribed
first denominator.

This is the bridge needed for a finite residue-multiset proof. The
proposed four-occurrence bound for accepting inputs in the residual
class 121 is still unproved here. No additional prime class is settled.
