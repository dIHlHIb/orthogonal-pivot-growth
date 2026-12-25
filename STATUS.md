# Lean 4.19.0 coverage

Theorem 1 is **not** proved in Lean. The table lists the row estimates and the four finite witnesses that are. The files use integer arithmetic, with no floating-point operations or native_decide.

| Claim | Status | Lean name and scope |
|---|---|---|
| Last-row estimate in Lemma 2 | PROVED | `Pivot.cap` for every list of length at least five satisfying the tail inequalities, in arbitrary positive integer units t. `Pivot.scale` fixes s = 2^(n−1). |
| Sharpness of this row estimate | PROVED | `Pivot.exactRow` and `Pivot.sharp` for the unmodified inverse row in every order from two on. `Pivot.orderFive` attains the bound at the minimum order of the cap. |
| Last inverse row in the two-block construction | PROVED in part | `Pivot.modified` starts from the paper's explicit inverse-block formula. `Pivot.lossBound` and `Pivot.localLoss` bound the perturbation. Matrix inversion itself is outside the proof. |
| Limit of the last-column ratio | PROVED | `Pivot.lower` and `Pivot.upper`, with `Pivot.enough`, give an explicit modulus for both parities. Examples use m = 42 and b = 42 or 43. |
| All eight nine-place truncations from the last column | PROVED | `Pivot.table` checks the squared ratio from that row alone. |
| Full finite witnesses with diagonal-first ties | PROVED | `Witness.n12`, `Witness.n13`, `Witness.n24`, `Witness.n25` prove `Witness.Result`, including strict bounds 1/3 and 4/9 for the squared normalized growth. These are also examples satisfying the checker hypotheses. |
| Full active maxima at orders 40, 41, 64, 65 | NOT covered | Only the row calculation above is checked at these orders. |
| Theorem 1 | NOT covered as a theorem | Only the row estimates and four finite witnesses above are proved. The general LU and QR reductions, real input maximum over **all** columns, strict perturbation and tie-independent suprema, determinant sign, complete pivoting and excess limit are NOT covered. |

## Units and meaning

In `Pivot.Row`, the list consists of t times the absolute inverse-row entries. Write S = st, E for the sum of their squares and M for their maximum. Lemma 2 needs E/(SM) ≤ 2/3 + 4/(3s²). The proof splits at 5M = S. Equality for the unmodified row concerns this ratio only.

For the two-block formula t = 4. Indices start at zero. The extra row repeats index floor(m/2). For every positive integer k, m ≥ 42k and b equal to m or m+1, the ratio E/(SM) differs from 2/3 by at most 1/(3k). Under the paper's orthogonality identities this uses the largest absolute entry **in the last column** as input scale. Extending it to the entire matrix requires the subspace estimates in the paper.

`Witness.sound` converts a Boolean certificate to explicit conditions on a square list of integer column directions. Divide each by the square root of its positive squared norm to interpret the orthogonal input. `Witness.orthoSound` gives pairwise orthogonality. `Witness.runSound` and `Witness.columnsSound` enforce elimination in order. The stored update is 4x − cp, with p the current entry of the pivot row and c four times the multiplier. This multiplies the squared divisor by sixteen. At each pivot the tail must cancel using the prescribed multipliers, allowed by `Witness.admissible`. The initial and global squared maxima have upper bounds and attaining entries. The last scalar attains the global bound. The checker compares exact integers for truncation, including equality at the lower edge. Its input directions were generated from the supplied forward construction. No generator runs during checking.

Run `sh check.sh` from the repository root. It checks the axiom reports and rejects a reduction of 4 to 3 in the correction term, a one-unit increase of the order-12 truncation and a one-unit increase of the order-65 row truncation. Lean and shell code are MIT. This text is CC BY 4.0.
