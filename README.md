# Erdős Problem 652: Product Lower Bound for Distinct Distances

Machine-checked Lean 4 / Mathlib formalization of the distinct-distances product lower bound for [Erdős Problem 652](https://www.erdosproblems.com/652), structured for verification by the [Palomar Registry](https://palomar-registry.org).

## Theorem Formalized

The statement matches `FormalConjectures/ErdosProblems/652.lean` in [`google-deepmind/formal-conjectures`](https://github.com/google-deepmind/formal-conjectures/blob/fd5737c67684dc91279cdb2d54f7627e5e924b3c/FormalConjectures/ErdosProblems/652.lean) (pinned commit `fd5737c67684dc91279cdb2d54f7627e5e924b3c`) verbatim, using only Mathlib imports:

- **`Erdos652.erdos_652.variants.product`**:
  There exists a constant $c > 0$ such that for every finite set $P \subseteq \mathbb{R}^2$ and any two distinct points $p, q \in P$,
  $$c \cdot |P| \le R(p) \cdot R(q),$$
  where $R(x) = \#\{\mathrm{dist}(y, x) : y \in P \setminus \{x\}\}$ is `distinctDistancesFrom P x`.

Our proof establishes the sharp constant $c = \frac{1}{4}$ (attained by the 4 vertices of two unit equilateral triangles sharing edge $pq$, where $R(p) = R(q) = 1$).

### Proof Overview

1. Fix distinct points $p, q \in P \subseteq \mathbb{R}^2$ and set $v = q - p \neq 0$, so $v_0^2 + v_1^2 > 0$.
2. For any point $x \in \mathbb{R}^2$ with $\mathrm{dist}(x, p) = r_1$ and $\mathrm{dist}(x, q) = r_2$, subtracting the squared distance equations uniquely determines the inner product $\langle x - p, v \rangle$.
3. By the two-dimensional Lagrange identity
   $$\langle x - p, v \rangle^2 + \langle x - p, v^\perp \rangle^2 = \|x - p\|^2 \|v\|^2,$$
   where $v^\perp = (-v_1, v_0)$, the square $\langle x - p, v^\perp \rangle^2$ is also uniquely determined.
4. Among any three points sharing $(r_1, r_2)$, two must have identical projections onto both $v$ and $v^\perp$; since $\det(v, v^\perp) = v_0^2 + v_1^2 \neq 0$, those two points coincide. Hence every fiber of $x \mapsto (\mathrm{dist}(x, p), \mathrm{dist}(x, q))$ has cardinality at most $2$.
5. Applying fiber counting to $S = (P \setminus \{p\}) \setminus \{q\}$ into $D_p \times D_q$ yields $|S| \le 2 |D_p| |D_q|$. Since $|P| = |S| + 2$ and $|D_p|, |D_q| \ge 1$, we conclude $|P| \le 4 |D_p| |D_q|$, i.e. $\frac{1}{4} |P| \le R(p) R(q)$.

## Repository Layout

- `Challenge.lean` — Minimal Mathlib-only statement surface (with `sorry` placeholder).
- `Erdos652.lean` — Complete proof of `Erdos652.erdos_652.variants.product`.
- `Solution.lean` — Thin re-export of `Erdos652` for Palomar Comparator verification.
- `comparator.json` — Palomar Comparator configuration targeting `Erdos652.erdos_652.variants.product` under standard axioms (`propext`, `Quot.sound`, `Classical.choice`).
- `formalization.yaml` — `formalization.yaml` v0.4 metadata.

## Building

```bash
lake exe cache get
lake --wfail build Erdos652
lake --wfail build Solution
lake build Challenge
```

## License

MIT License (see [LICENSE](LICENSE)). The verbatim upstream theorem statement `Erdos652.erdos_652.variants.product` and supporting definition `distinctDistancesFrom` originate from `google-deepmind/formal-conjectures` (`FormalConjectures/ErdosProblems/652.lean` and `FormalConjecturesForMathlib/Geometry/Metric.lean`, commit `fd5737c67684dc91279cdb2d54f7627e5e924b3c`, Apache-2.0).
