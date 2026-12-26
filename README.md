# The sharp constant for partial pivoting on orthogonal matrices

dIHlHIb · [Paper](paper.pdf) · [TeX source](paper.tex)

## Question and result

[Peca-Medlin](https://arxiv.org/pdf/2308.16146v2#page=13) (Theorem 3.9) states that the worst growth over the orthogonal matrices of order n is c·2^(n−1)(1+o(1)) for a constant c in [1/√3, 1), and asks for the precise value. The paper says its arguments may suggest c in [1/√3, 2/3] and conjectures c = 1/√3. [Stepaniants](https://github.com/ajt60gaibb/OpenProblemsInNLA/issues/126) gave an order-eight counterexample to finite extremality. That example leaves the asymptotic coefficient open. Peca-Medlin's [research page](https://sites.google.com/view/john-peca-medlin/research) lists ongoing work on the coefficient.

For real orthogonal inputs of order n the worst element growth under partial pivoting, divided by 2^(n−1), tends to **2/3**. The same limit holds for the worst excess over complete pivoting on the same input. The proof gives a uniform cap and a two-block family in both parities. To get strict pivots take a vanishing perturbation at each fixed order first.

## Reproduce the table

Run in this folder with Python 3.9 or newer. Only the standard library is needed.

```sh
python3 -B check.py
```

[Forward elimination](forward.py) compares every active maximum and verifies the multipliers. [Reverse orthogonalization](reverse.py) builds inverse rows separately. The script checks agreement for eight orders and prints the squared normalized growth truncated to nine decimal places. At order 64 it prints 0.444444438.

## Lean checks

Theorem 1 is **not** proved in Lean. The LU and QR reductions, the step from real orthogonal factors to the integer column model below, arbitrary tie rules, the determinant sign and the complete-pivot comparison remain outside. Run `sh check.sh` with Lean 4.19.0 and Std.

Lean proves the inverse-row bound in Lemma 2 in common integer units, and convergence to 2/3 for the last-column ratio from the explicit two-block formula in both parities. It checks all eight truncations for that ratio and verifies full diagonal-first elimination on orthogonal witnesses at orders 12, 13, 24 and 25.

It also proves the column comparison of Section 5 in a model with integer directions. For block size m ≥ 2000, at orders 2m and 2m+1, after normalization the first entry of the last column strictly dominates every entry of every competing direction. Competing directions lie in the span of the first m columns, or in its orthogonal complement with the first-row budget as a hypothesis. For every k ≥ 1 and m ≥ max(2000, 42k) the resulting ratio differs from 2/3 by at most 1/(3k). [Coverage and theorem names](STATUS.md).

## Limits

These tests use exact arithmetic and diagonal-first ties. The proof covers arbitrary tie choices via suprema. Finite optimality, practical rounding errors and typical performance remain outside the claim.

Proofs, programs and text were produced with heavy use of AI systems. Independent AI reviews re-derived the proofs. No human expert or journal has reviewed this work.

The [license](LICENSE) is MIT for code and CC BY 4.0 for the article and README. See [CITATION.cff](CITATION.cff) for citation details.
