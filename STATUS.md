# Lean 4.19.0 coverage

Theorem 1 is **not** proved in Lean. Missing are the LU and QR reductions, the step from real orthogonal factors to the integer column model, arbitrary tie rules, the determinant sign and the complete-pivot comparison. The table lists the row and column estimates and the four finite witnesses that are proved. The files use integer arithmetic, with no floating-point operations or native_decide.

| Claim | Status | Lean name and scope |
|---|---|---|
| Last-row estimate in Lemma 2 | PROVED | `Pivot.cap` for every list of length at least five satisfying the tail inequalities, in arbitrary positive integer units t. `Pivot.scale` fixes s = 2^(n−1). |
| Sharpness of this row estimate | PROVED | `Pivot.exactRow` and `Pivot.sharp` for the unmodified inverse row in every order from two on. `Pivot.orderFive` attains the bound at the minimum order of the cap. |
| Last inverse row in the two-block construction | PROVED in part | `Pivot.modified` starts from the paper's explicit inverse-block formula. `Pivot.lossBound` and `Pivot.localLoss` bound the perturbation. Matrix inversion itself is outside the proof. |
| Limit of the last-column ratio | PROVED | `Pivot.lower` and `Pivot.upper`, with `Pivot.enough`, give an explicit modulus for both parities. Examples use m = 42 and b = 42 or 43. |
| All eight nine-place truncations from the last column | PROVED | `Pivot.table` checks the squared ratio from that row alone. |
| Full finite witnesses with diagonal-first ties | PROVED | `Witness.n12`, `Witness.n13`, `Witness.n24`, `Witness.n25` prove `Witness.Result`, including strict bounds 1/3 and 4/9 for the squared normalized growth. These are also examples satisfying the checker hypotheses. |
| Full active maxima at orders 40, 41, 64, 65 | NOT covered | Only the row calculation above is checked at these orders. |
| §5 first block | PROVED in integer directions | `Pivot.spanColumns` gives the squared bound 74/100 for all coordinates when m ≥ 2000. |
| §5 orthogonal complement | PROVED in integer directions | `Pivot.difference`, `Pivot.perpColumns` cover every coordinate except the first top one for m ≥ 6, in both shapes. |
| §5 row one | PROVED | `Pivot.firstShare` proves that the first last-column entry attains the peak and its squared share exceeds 74/100 for m ≥ 2000. `Pivot.rowBudget` derives the two-column bound from a zero dot product of two signed directions. Its use for the signed last direction is not assembled in Lean. |
| §6 input maximum and ratio | PROVED in part | `Pivot.dominates`, `Pivot.allColumns` give strict dominance over every nonzero competing direction in the stated spaces with the row budget. The same explicit two-sided ratio estimate holds for every k ≥ 1, m ≥ max(2000,42k). |
| Theorem 1 as a real limit of suprema | NOT covered | Still missing LU, QR, the actual inverse identity, realization of the column hypotheses, real scalars, strict perturbation, determinant sign, arbitrary ties, complete pivoting and excess. |

## Units and meaning

In `Pivot.Row`, the list consists of t times the absolute inverse-row entries. Write S = st, E for the sum of their squares and M for their maximum. Lemma 2 needs E/(SM) ≤ 2/3 + 4/(3s²). The proof splits at 5M = S. Equality for the unmodified row concerns this ratio only.

For the two-block formula t = 4. Indices start at zero. The extra row repeats index floor(m/2). For every positive integer k, m ≥ 42k and b equal to m or m+1, the ratio E/(SM) differs from 2/3 by at most 1/(3k). The ratio is E/(SM) in those units. The added proof identifies the full maximum conditional on the column model below.

For the first m columns, `InSpan` gives v=Aₘx and 4y=7Zx−4u with u the sum of x. For all later columns except the last, `Perp` requires zero dot product with each of the first m columns of 4L. Entries of v and y are in common integer units within a direction. Dividing by the square root of their combined mass normalizes it. Denominators can be cleared for rational directions. `Competitor` also requires the two normalized first-row squares to sum to at most one for later columns. In `rowBudget` the list pairs the remaining signed entries of the two directions. The last direction is specified by its absolute entries `modified`.

The proof uses 7(vᵢ−vᵢ₊₁)=8yᵢ−4yᵢ₊₁+4u and 8yₘ=7vₘ−u in one-based notation. Summing (yᵢ+u)² bounds (4u)² by one percent of the bottom mass. Short linear forms then suffice via `Pivot.cauchy` and `Pivot.short`. The perpendicular proof uses adjacent differences and the second difference at the duplicate. This proves eventual separation, without claiming the paper's finer individual bounds. `Pivot.spanExample` works for all large orders, and `Pivot.perpExample` uses opposite entries on the repeated rows in every large odd order.

`Witness.sound` converts a Boolean certificate to explicit conditions on a square list of integer column directions. Divide each by the square root of its positive squared norm to interpret the orthogonal input. `Witness.orthoSound` gives pairwise orthogonality. `Witness.runSound` and `Witness.columnsSound` enforce elimination in order. The stored update is 4x − cp, with p the current entry of the pivot row and c four times the multiplier. This multiplies the squared divisor by sixteen. At each pivot the tail must cancel using the prescribed multipliers, allowed by `Witness.admissible`. The initial and global squared maxima have upper bounds and attaining entries. The last scalar attains the global bound. The checker compares exact integers for truncation, including equality at the lower edge. Its input directions were generated from the supplied forward construction. No generator runs during checking.

Run `sh check.sh` with the pinned toolchain. The clean build uses only Std and earlier modules, audits the axiom reports and rejects five changes. These decrease the sharp correction by one, raise the lower coefficient from two to three, lower the column bound from 74/100 to 73/100, and raise the order-12 truncation and the order-65 row truncation by one. No native_decide is used.

Copyright 2026 dIHlHIb. Lean and shell code are MIT. This text is CC BY 4.0.
