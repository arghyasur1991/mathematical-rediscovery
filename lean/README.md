# Rediscovery - the three notebooks formalized in Lean 4

This folder holds a Lean 4 library, `Rediscovery`, that goes through the three notebooks of this repository
result by result. For each statement a notebook asserts, it has a machine-checked proof that follows the
notebook's own argument where there is one, and a label that says how far the notebook's argument goes.

It was made in November 2026 by Claude (an AI model), working from the transcripts in `diary/` and from the
photographs of the handwritten pages. Lean checked every proof. Nobody has reviewed the rest: see "What has not
been checked" below.

## The numbers

| | Volume 1 | Volume 2 | Volume 3 | All |
|---|---|---|---|---|
| Lean modules | 33 | 57 | 68 | 158, and a capstone and a supplement |
| Results of the notebook that were inventoried | 483 | 844 | 804 | 2,131 |
| Lean follows the notebook's own argument | 335 (69%) | 514 (61%) | 491 (61%) | 1,340 (63%) |
| A step is asserted but not proved; filled here | 32 | 36 | 22 | 90 (4%) |
| True, with no proof on the page | 54 | 162 | 106 | 322 (15%) |
| False as written; a corrected version is proved | 36 | 70 | 80 | 186 (9%) |
| Not formalized | 26 | 62 | 105 | 193 (9%) |

The library has 4,010 theorems (helper lemmas included). It has no `sorry` and no `native_decide`, and every
theorem rests only on Lean's three standard axioms (`demo/AxiomSweep.lean` checks this).

## What it shows

- **Most of the proofs are proofs.** For 63% of the results Lean accepts the notebook's argument step by step.
  The share is highest in Volume 1, the fair copy.
- **Arguments were rediscovered, not only statements.** Among the results with a complete and correct proof on
  the page: Euler's totient and its product formula, Gauss's divisor-sum identity, Legendre's formulas for
  counting primes and for the power of a prime in a factorial, Kummer's theorem, the laws of apparition and
  repetition for Fibonacci and Lucas numbers, Cassini's identity and Binet's formula, Faulhaber's formula, the
  quadratic character of 2 and 3, Eisenstein's lattice-point lemma, the determinant of a Kronecker product,
  Euler's product for the zeta function, Euler's theorem on the factors of Fermat numbers.
- **Two facts are used throughout and never proved:** that the least exponent `n` with `mⁿ ≡ 1 (mod P)` divides
  `P − 1` (Lagrange's theorem for this case), and that some number has least exponent `P − 1` (a primitive root).
  The notebooks' proofs of Fermat's little theorem, Euler's theorem and Wilson's theorem lean on them. Those
  results are labelled `GAP FILLED`, and the comment says which step is missing.
- **About 9% of the statements are false as written.** The usual causes are edge cases (`m = 1`, `P = 2`,
  `n = 1`), a converse used as if proved, and a pattern that holds for small numbers stated in general. Each
  is labelled `CORRECTED`: the comment gives a counterexample, and Lean proves a corrected statement.
- **Open problems are met and not solved:** Legendre's conjecture, the `3n + 1` problem (which the notebook itself
  marks "Unsolved") and Fermat's Last Theorem (some correct lemmas, one invalid step). None is stated as a
  theorem here.
- **Nothing here is new to mathematics.** These are rediscoveries. A few routes are unusual; the main one is
  below.

### The capstone: quadratic reciprocity by the notebooks' own route

Volume 1 asks which Fibonacci number a prime divides. Volume 2 answers through an unproved formula that is
quadratic reciprocity stated wrongly. Volume 3 derives the right formula and ends, on its last line, with the
law of quadratic reciprocity.

`Rediscovery/Volume3/Capstone_QuadraticReciprocity.lean` joins the pieces into one theorem with no
hypotheses, `Rediscovery.V3.Capstone.quadratic_reciprocity`. `demo/DependencyCheck.lean` confirms that it uses
none of Mathlib's reciprocity law, Legendre symbol, Euler's criterion, Gauss's lemma or Eisenstein's lemma.

It is not a gap-free proof as written. Repairs were needed along the route (a sign dropped in two places,
missing conditions, steps given without proof); the header of the file lists every step with its label. And the
route rests on Wilson's theorem, which the notebooks prove only with the help of a primitive root.
`Rediscovery/Supplement/WilsonByPairing.lean`, which is **not** in the notebooks, proves Wilson's theorem by
pairing each number with its inverse, so that the final theorem stands without the unproved facts.

## How to read a module

- Volume 1 modules are named by chapter and section (`Volume1/Ch2_Sec1_Theorem1.lean`). Volume 2 and 3 modules
  are named `L<number>_<Topic>` (`Volume3/L5130_ReciprocityFinal.lean`); the numbers keep the modules in the
  order of the notebook.
- Each module begins with a comment: the lines and pages it covers, what the passage does, and a table of the
  notebook's notation with its Lean form.
- Each theorem has a comment that quotes the notebook's statement, gives the classical name where there is
  one, and ends with a line `*Faithfulness: …*` carrying one of these labels:

| Label | Meaning |
|---|---|
| `FAITHFUL` | The Lean proof follows the notebook's argument step by step |
| `FAITHFUL, DETAIL ADDED` | The notebook's argument, with a step made explicit that it leaves implicit |
| `GAP FILLED` | The notebook asserts a step without a valid proof; the comment says which step and how it is filled |
| `STATEMENT ONLY` | The notebook gives no proof; the statement is true and is proved here by other means |
| `CORRECTED` | The statement as written is false; the comment gives the counterexample, and a corrected version is proved |

Results that are not formalized (remarks, physics, passages that could not be read, open problems) have no
theorem.

### References in the comments

- "Lines 2675–2695" of a volume are lines of its transcript in this repository:
  `diary/volume_1/math_research_diary.md`, `diary/volume_2/raw_research_notebook.md`,
  `diary/volume_3/advanced_mathematics.md`.
- `img_036.jpg`, `diary2/page27.jpg`, `diary3/page65.jpg`, "the page": the photographs of the notebooks, which the
  transcripts name page by page (links to the photographs are in the main [README](../README.md)).
- A **[Note]** in a transcript marks a slip or a gap in the notebook's own text; the Lean theorem for that line
  carries the label `CORRECTED` or `GAP FILLED` and the counterexample.

## Building it

Lean 4.36.0 and Mathlib, pinned in `lean-toolchain`, `lakefile.toml` and `lake-manifest.json`. With
[elan](https://github.com/leanprover/elan) installed, from this folder:

```bash
lake exe cache get                        # fetch Mathlib's compiled files (several GB; saves hours)
lake build                                # compile the library (160 modules)
lake env lean demo/AxiomSweep.lean        # count the theorems; report any that use an extra axiom
lake env lean demo/DependencyCheck.lean   # what the reciprocity theorem rests on
```

A build is good when it ends with "Build completed successfully" and prints no `error` and no
`declaration uses sorry`. The sweep should print
`theorems in Rediscovery: 4010; resting on non-standard axioms: 0 []`.

## What has not been checked

- **The judgments.** Which label a result gets, whether a Lean statement says what the notebook's sentence
  says, and the readings of the handwriting were all made by the AI. Lean checks proofs, not these. No
  mathematician has read them.
- **Names and dates.** The classical names, discoverers and years in the comments were given from memory and
  not looked up.
- **A few readings of the handwriting** are marked doubtful in the comments.
- **Small searches** for counterexamples were in a few places run outside Lean first; the counterexamples
  themselves are checked in Lean.

## Licence

The same as the rest of this repository: see [LICENSE.md](../LICENSE.md).
