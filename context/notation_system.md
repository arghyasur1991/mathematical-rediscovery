# Notation System: My Terms → Classical Terms

## The Challenge

At ages 11-16 (2002-2007), I was discovering patterns in number theory and Fibonacci sequences. But I didn't know the classical terminology. I had to invent my own.

This document maps **my notation** to **classical mathematical terminology**.

---

## Core Concepts

### 1. ORV (Original Repeating Value)

**My Definition**: The period length of the decimal expansion of 1/p where p is prime.

**Classical Term**: **Multiplicative Order**

**Formal Definition**: For prime p and base b, the multiplicative order is the smallest positive integer k such that b^k ≡ 1 (mod p).

**Example**:
- 1/7 = 0.142857142857... (period = 6)
- My notation: ORV(7) = 6
- Classical: ord₇(10) = 6 (multiplicative order of 10 modulo 7)

**Why I Called It ORV**: It was the first "original" pattern I discovered, and it had "value" in understanding prime behavior. The name stuck.

---

### 2. R-series (Remainder Series)

**My Definition**: The sequence of remainders when repeatedly multiplying by 10 and dividing by p.

**Classical Term**: **Remainder Sequence in Modular Arithmetic** / **Orbit under Multiplication**

**Formal Notation**: {10^n mod p : n = 0, 1, 2, ...}

**Example** (for p=7):
- Start: 1
- ×10 mod 7: 10 mod 7 = 3
- ×10 mod 7: 30 mod 7 = 2
- ×10 mod 7: 20 mod 7 = 6
- ×10 mod 7: 60 mod 7 = 4
- ×10 mod 7: 40 mod 7 = 5
- ×10 mod 7: 50 mod 7 = 1 (cycle complete)

My R-series: (1, 3, 2, 6, 4, 5, 1, ...)

**Why I Called It R-series**: "R" for Remainder. The series of remainders forms a pattern.

**Key Insight**: The R-series has a cyclic structure, and its period equals the ORV.

---

### 3. M-series (Mean/Middle Series)

**My Definition**: The sequence of quotients when performing the division to get decimal expansion.

**Classical Term**: No direct single term. Related to **Quotient Sequence** or **Digit Sequence**.

**Example** (for 1/7):
```
1 ÷ 7 = 0 remainder 1 → quotient = 0 (but we skip leading zeros)
10 ÷ 7 = 1 remainder 3 → M₁ = 1
30 ÷ 7 = 4 remainder 2 → M₂ = 4
20 ÷ 7 = 2 remainder 6 → M₃ = 2
60 ÷ 7 = 8 remainder 4 → M₄ = 8
40 ÷ 7 = 5 remainder 5 → M₅ = 5
50 ÷ 7 = 7 remainder 1 → M₆ = 7
```

My M-series: (1, 4, 2, 8, 5, 7)

**Note**: This is just the decimal digits of 1/7 = 0.142857

**Why I Called It M-series**: I don't remember the exact reasoning. Possibly "M" for "Middle" (between divisions) or "Mean" (average-related concepts I was exploring).

**My Analysis**: I studied the frequency distribution of quotients, symmetry properties, and sum formulas. This analysis (Chapter 3) may have some original elements.

---

### 4. π-function (Pi-function)

**My Definition**: π(p) = ORV(p) = the period of 1/p

**Classical Term**: **Multiplicative Order Function**: ord_p(10)

**Not to be confused with**:
- π(x) = **Prime Counting Function** (classical notation)
- The number π ≈ 3.14159...

**Why I Called It π-function**: Honestly, I was 12-13. I thought π looked cool and mathematical. In hindsight, this was a terrible choice because it clashes with prime counting function notation. But it was my notation.

**Example**:
- π(7) = 6 (period of 1/7)
- π(13) = 6 (period of 1/13)
- π(3) = 1 (period of 1/3 = 0.333...)

---

### 5. Compound π-function

**My Definition**: An extension of the π-function to composite numbers and special cases.

**Classical Term**: Carmichael's Lambda Function λ(n) (but not exactly—my definition was slightly different)

**What I Did**: I tried to generalize the period concept from primes to all integers. I partially reinvented Carmichael's function but with some differences in approach.

**Status**: This was less developed in my diary. More exploratory than rigorous.

---

### 6. C-tendency or C_a (Coprime Tendency)

**My Definition**: C_a = the count of numbers less than 'a' that are coprime to 'a'.

**Classical Term**: **Euler's Totient Function φ(n)**

**Formal Definition**: φ(n) = |{k : 1 ≤ k ≤ n, gcd(k,n) = 1}|

**Example**:
- C₁₀ = φ(10) = 4 (coprimes: 1, 3, 7, 9)
- C₁₂ = φ(12) = 4 (coprimes: 1, 5, 7, 11)
- C_p = φ(p) = p-1 for prime p

**Why I Called It C-tendency**: "C" for coprime. "Tendency" because I was measuring the "tendency" of numbers to be coprime to a given number. It felt like a natural descriptor.

**What I Proved**:
- Basic properties of C_a
- Multiplicative property: C_{ab} = C_a · C_b when gcd(a,b) = 1
- Formula for prime powers: C_{p^k} = p^k - p^{k-1}
- **Gauss's Identity**: Sum of φ(d) over all divisors d of n equals n

This was **241 years after Euler** discovered φ(n) in 1763.

---

### 7. Relative Coprime Tendency

**My Definition**: Percentage of numbers coprime to a, relative to a.

**Classical Term**: Ratio φ(n)/n

**Formula**: RCT(a) = C_a / a = φ(a) / a

**Example**: 
- RCT(10) = 4/10 = 0.4 = 40%
- RCT(prime p) = (p-1)/p → 1 as p → ∞

**Why This Matters**: This ratio appears in probability and analytic number theory.

---

### 8. Factor Tendency

**My Definition**: Count of divisors of n (including 1 and n).

**Classical Term**: **Divisor Function τ(n)** or **d(n)**

**Example**:
- Factor_tendency(12) = τ(12) = 6 (divisors: 1, 2, 3, 4, 6, 12)
- Factor_tendency(prime p) = τ(p) = 2

---

### 9. Prime Capacity

**My Definition**: An estimated count of primes up to n using coprime tendency.

**Classical Term**: Related to **Prime Counting Function π(x)**, but my approach was heuristic, not rigorous.

**What I Did**: I used Euler's product formula and coprime tendency to estimate prime density. This led me to a heuristic argument about primes between consecutive squares (**Legendre's Conjecture** - still unproven in 2026!).

**Status**: Not rigorous, but pedagogically interesting as teenage exploration.

---

### 10. G (Golden Ratio in Fibonacci Context)

**My Definition**: G = lim_{n→∞} F_{n+1}/F_n where F_n is the nth Fibonacci number.

**Classical Term**: **Golden Ratio φ** (phi) = (1+√5)/2

**Why I Called It G**: "G" for "Golden" ratio. Later (Chapter 7), I generalized this to arbitrary recursive sequences.

**Value**: G = (1+√5)/2 ≈ 1.618033988...

---

### 11. Power Rule (for Fibonacci)

**My Formula**: G^n = (F_n/b)·G + F_{n-1}

**Classical Context**: This is related to **Binet's Formula**:
F_n = (φⁿ - ψⁿ)/√5 where φ = (1+√5)/2, ψ = (1-√5)/2

**What I Did**: I derived the recurrence structure that underlies Binet's formula, but I expressed it recursively rather than as a closed form.

---

## Comparison Table

| My Notation | Classical Notation | Field | Discovered By | Year | My Age |
|-------------|-------------------|-------|---------------|------|--------|
| ORV(p) | ord_p(b) | Number Theory | Gauss (systematized) | 1801 | 11-12 |
| R-series | Remainder sequence | Modular Arithmetic | Ancient | - | 11-12 |
| M-series | Quotient/digit sequence | - | - | - | 12-13 |
| π-function | Order function | Group Theory | Various | 1700s | 12-13 |
| C_a | φ(n) Euler's Totient | Number Theory | Euler | 1763 | 13-14 |
| Factor Tendency | τ(n) Divisor function | Number Theory | Ancient | - | 13-14 |
| Prime Capacity | π(x) approximation | Analytic NT | Various | 1800s | 14-15 |
| G (Golden Ratio) | φ (phi) | Fibonacci | Ancient Greeks | ~300 BCE | 14-15 |
| Power Rule | Binet's Formula components | Combinatorics | Binet, de Moivre | 1730-1843 | 14-16 |

---

## Why My Notation Matters

### 1. Proof of Independent Discovery

The fact that I used **completely different terminology** is strong evidence that I discovered these concepts independently, without knowing the classical names.

If I had read about "Euler's totient function" first, why would I call it "Coprime Tendency"?

### 2. Pedagogical Value

My notation was often more **descriptive** and **intuitive**:
- "Coprime Tendency" immediately tells you what it measures
- "ORV" captures the sense of discovery
- "R-series" makes the sequence nature explicit

Classical notation is efficient but can be opaque (φ, τ, π don't tell you what they measure).

**For teaching**: Maybe start with descriptive names, then introduce classical notation.

### 3. Framework Creation

By creating my own notation, I was forced to **understand the concepts deeply**. I couldn't just memorize symbols—I had to understand well enough to name them myself.

---

## What I Learned Later (RMO Preparation, 2008)

When preparing for Mathematical Olympiads, I finally read proper number theory books. That's when I learned:

- My "ORV" = multiplicative order
- My "C-tendency" = Euler's totient function φ(n)
- My "Theorem on R-series" = Fermat's Little Theorem
- My "Factorial Remainder Property" = Wilson's Theorem

**The surreal moment**: Reading "Fermat's Little Theorem" and thinking "I proved this two years ago in Chapter 2... I called it Theorem 1."

**The advantage**: Because I'd already explored these concepts, I *understood* them deeply. While other students memorized, I reconstructed proofs from first principles.

This gave me a competitive edge in RMO/INMO.

---

## For Researchers Using This Material

If citing this work, please use both notations:

**Example**: "Sur's 'ORV' (multiplicative order) concept..." or "The R-series (remainder sequence modulo p)..."

This preserves both the historical context of independent discovery and the connection to classical mathematics.

---

## Notation Evolution

My notation evolved over the 5 years:

**Early (Age 11-12)**:
- Simple, descriptive names
- Focused on concrete examples
- Notation introduced as needed

**Middle (Age 13-14)**:
- More systematic notation
- Subscripts and superscripts
- Connection between concepts

**Later (Age 15-16)**:
- Generalization (Chapter 7)
- Abstract parameters (a, b in recurrence)
- More sophisticated symbolic manipulation

This evolution mirrors how mathematicians historically developed notation—starting concrete, becoming abstract.

---

**Key Insight**: Notation isn't just shorthand. It's a **framework for thinking**. By creating my own notation, I created my own way of understanding these concepts.

That's the real value—not the symbols themselves, but the cognitive framework they represent.
