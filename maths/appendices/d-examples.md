# Examples and counterexamples

Notation, and (Z), are in [1-setting.md](../1-setting.md); (P), with its two parts, blocked below and blocked above, is in [c-other-starts.md](c-other-starts.md). The examples are all proved in Lean ([statements](#in-lean)). The motivating example has its own file: [4-fast-reversion.md](../4-fast-reversion.md).

## How (Z) holds and fails

Let $G(t) := \min(t, 1) + (t - 2)^+$, which pauses at the value $1$ for $t \in [1, 2]$, and let $f(t, x) := G(t) - m(x)$ with $m$ continuous. The field is time-monotone, and $f(\cdot, x)$ vanishes on a time interval exactly when $m(x) = 1$; there $\zeta(x) = 2$. How $m$ passes through the value $1$ decides (Z) at such a level. Put $r(x) := \mathrm{sgn}(x - 1)\ |x - 1|^{1/2}$, so that $f$ is not Lipschitz in $x$ at the level $1$.

| $m$ near $x = 1$ | $\zeta$ near $1$ | (Z) at $1$ |
| --- | --- | --- |
| $1 + r$ | a step: below $1$ on the left, above $2$ on the right | holds |
| $1 + r$ on the left, $1 + r(x) \cos(\log(x - 1))$ on the right | on the right, oscillates between values below $1$ and values above $2$ | holds |
| $1 - \lvert x - 1 \rvert^{1/2}$, a cusp | $\zeta(1) = 2$, and $\zeta < 1$ at the other levels near $1$ | fails |

The [uniqueness figure](../../figures/uniqueness.svg) shows these three cases in one field, and a fourth: a spike of $\zeta$ that is continuous, where (Z) holds. In the last case of the table, with $m = 1 - |x - 1|^{1/2}$ on $[15/16, 17/16]$, start at $(1, 15/16)$, where $f > 0$, so (P) holds. The solution comes to the level $1$ at $t = 3/2$. It may stay there until any $s \in [3/2, 2]$, and then follow $1 + (t - s)^2/4$ until $t = 2$.

**(Z) where $\zeta$ is continuous from neither side.** Let $C \subset [1, 2]$ be a fat Cantor set: closed, nowhere dense, and of positive measure near each of its points. The autonomous field $f(t, x) := \mathrm{dist}(x, C)^{1/2}$ is time-monotone, and (P) holds at the start $(0, 0)$. Its zero path is $+\infty$ on $C$ and $-\infty$ off $C$. So (Z) holds at every level, and the solution is unique. This agrees with the classical criterion for autonomous equations ([Fjordholm 2018](#fjordholm2018sharp)).

## Each hypothesis is needed

Each field below has two different solutions from $(0, 0)$.

- **Without (Z).** $f(t, x) = |x - 1|^{1/2}$ satisfies (P), and the level $1$ is flat for all time. The solution $1 - (1 - t/2)^2$ comes to the level at $t = 2$. It may stay there until any time $s \ge 2$, and then follow $1 + (t - s)^2/4$.
- **Without blocked below.** $f(t, x) := t - 3\sqrt{-x}$ for $x \le 0$ and $f(t, x) := t$ for $x \ge 0$ is strictly increasing in time, so (Z) holds, and the start is on the zero path. But $f < 0$ near the start on every line going down from it. Both $t^2/2$ and $-t^2$ are solutions. This is a case of the [motivating example](../4-fast-reversion.md#a-start-with-zero-variance).
- **Without blocked above.** Let $S := \lbrace 0 \rbrace \cup \bigcup_{n \ge 1} [-2 \cdot 4^{-n}, -4^{-n}]$ and $f(t, x) := \mathrm{dist}(x, S)^{1/2} + (t - 1)^+$. Then $\zeta = 1$ on $S$ and $-\infty$ off it, so (Z) holds at every level, even at $0$, and the start is blocked below, through the gaps of $S$. The level $0$ is blocked until $\zeta(0) = 1$, but nothing blocks the start above: until then, both $0$ and $t^2/4$ are solutions. The classical $x' = \sqrt{x \vee 0}$ fails both parts of (P).
- **Without (N).** $f(t, x) = 1 + \sqrt{|x - t|}$ is positive everywhere. With $y = x - t$ the equation becomes $y' = \sqrt{|y|}$, which has many solutions.

## "Needed" and "sharp"

The list above shows that no hypothesis can be removed: without it, some field has two solutions. Sharpness ([Theorem 1′](../2-uniqueness.md#z-is-sharp), [Theorem 4](c-other-starts.md#uniqueness-and-sharpness)) is stronger: let (Z) fail at one level, or (P) at a start, in any way; then some field with the same zero path has two solutions. It is proved in Lean for both. (Z) and (C) together are sharp in another sense, about the region $\lbrace f \le 0 \rbrace$: [Theorem 2′](../3-singular-limit.md#z-and-c-are-jointly-sharp).

Neither is necessary for a given field. For example, $f(t, x) = |x - 1|$ fails (Z) at the level $1$, but it is Lipschitz, so its solutions are unique; $f(t, x) = x$ fails (P) at $(0, 0)$, and is Lipschitz too.

## In Lean

- [ZeroPathExamples.lean](../../lean/TimeMonotoneODEs/Appendices/ZeroPathExamples.lean): `pause_eq_essLimsup_iff` says how $m$ decides (Z); `pause_step`, `pause_oscillation` and `pause_cusp` are the rows of the table, the last with its two solutions. `exists_fatCantor` and `fatCantor_uniqueFrom` are the example on the Cantor set, `not_uniqueFrom_sqrt_abs` the one without (Z), and `uniqueFrom_abs_sub_one` is $|x - 1|$.
- [Examples.lean](../../lean/TimeMonotoneODEs/Appendices/Examples.lean): `not_uniqueFrom_pathField` (without blocked below) and `not_uniqueFrom_of_not_monotone` (without (N)).
- [StartExamples.lean](../../lean/TimeMonotoneODEs/Appendices/StartExamples.lean): `exists_not_uniqueFrom_of_not_blocked_above`, and `uniqueFrom_id`, the field $x$.

## References

<!-- references: written by scripts/references.py; do not edit -->

<a id="fjordholm2018sharp" name="fjordholm2018sharp"></a>Ulrik Skre Fjordholm (2018). Sharp uniqueness conditions for one-dimensional, autonomous ordinary differential equations. *Comptes Rendus Mathématique* 356, 916–921. [doi:10.1016/j.crma.2018.07.008](https://doi.org/10.1016/j.crma.2018.07.008)
