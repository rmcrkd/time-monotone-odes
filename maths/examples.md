# Examples and counterexamples

Notation is in [setting.md](setting.md), and the hypotheses in [hypotheses.md](hypotheses.md). Each claim below is checked on paper; none is in Lean yet.

## How (Z) holds and fails

Let $G(t) := \min(t, 1) + (t - 2)^+$, which pauses at the value $1$ for $t \in [1, 2]$, and let $f(t, x) := G(t) - m(x)$ with $m$ continuous. The field is time-monotone, and $f(\cdot, x)$ vanishes on a time interval exactly when $m(x) = 1$; there $\zeta(x) = 2$. How $m$ passes through the value $1$ decides (Z) at such a level. Put $r(x) := \mathrm{sgn}(x - 1)\ |x - 1|^{1/2}$, so that $f$ is not Lipschitz in $x$ at the level $1$.

| $m$ near $x = 1$ | $\zeta$ near $1$ | (Z) at $1$ |
| --- | --- | --- |
| $1 + r$ | a step: below $1$ on the left, above $2$ on the right | holds |
| $1 + r$ on the left, $1 + r(x) \cos(\log(x - 1))$ on the right | on the right, oscillates between values below $1$ and values above $2$ | holds |
| $1 - \lvert x - 1 \rvert^{1/2}$, a cusp | $\zeta(1) = 2$, and $\zeta < 1$ at the other levels near $1$ | fails |

The [uniqueness figure](../figures/uniqueness.svg) shows these three cases in one field, and a fourth: a spike of $\zeta$ that is continuous, where (Z) holds. In the last case of the table, with $m = 1 - |x - 1|^{1/2}$ on $[15/16, 17/16]$, start at $(1, 15/16)$, where $f > 0$, so (P) holds. The solution reaches the level $1$ at $t = 3/2$. It may stay there until any $s \in [3/2, 2]$, and then follow $1 + (t - s)^2/4$ until $t = 2$.

**(Z) where $\zeta$ is continuous from neither side.** Let $C \subset [1, 2]$ be a fat Cantor set: closed, nowhere dense, and of positive measure near each of its points. The autonomous field $f(t, x) := \mathrm{dist}(x, C)^{1/2}$ is time-monotone, and (P) holds at the start $(0, 0)$. Its zero path is $+\infty$ on $C$ and $-\infty$ off $C$. So (Z) holds at every level, and the solution is unique. This agrees with the classical criterion for autonomous equations ([Fjordholm 2018](#fjordholm2018sharp)).

## Each hypothesis is needed

Each field below has two different solutions from $(0, 0)$.

- **Without (Z).** $f(t, x) = |x - 1|^{1/2}$ satisfies (P), and the level $1$ is flat for all time. The solution $1 - (1 - t/2)^2$ reaches the level at $t = 2$. It may stay there until any time $s \ge 2$, and then follow $1 + (t - s)^2/4$.
- **Without free below.** $f(t, x) := t - 3\sqrt{-x}$ for $x \le 0$ and $t + x$ for $x \ge 0$ is strictly increasing in time, so (Z) holds, and the start is on the zero path. But $f < 0$ near the start on every line going down from it. Both $-t^2$ and $e^t - 1 - t$ are solutions.
- **Without blocked above.** Let $S := \lbrace 0 \rbrace \cup \bigcup_{n \ge 1} [-2 \cdot 4^{-n}, -4^{-n}]$ and $f(t, x) := \mathrm{dist}(x, S)^{1/2} + (t - 1)^+$. Then $\zeta = 1$ on $S$ and $-\infty$ off it, so (Z) holds at every level, even at $0$, and the start is free below, through the gaps of $S$. It waits until $\zeta(0) = 1$, but nothing blocks it above: both $0$ and $t^2/4$ are solutions. The classical $x' = \sqrt{x \vee 0}$ fails both parts of (P).
- **Without (N).** $f(t, x) = 1 + \sqrt{|x - t|}$ is positive everywhere. With $y = x - t$ the equation becomes $y' = \sqrt{|y|}$, which has many solutions.

## "Needed" and "sharp"

The list above shows that no hypothesis can be removed: without it, some field has two solutions. Sharpness ([Theorem 1′](uniqueness.md#p-and-z-are-sharp)) is stronger: let (Z) fail at one level, or (P) at a start, in any way; then some field with the same zero path has two solutions. It is proved for both, and in Lean for (Z).

Neither is necessary for a given field. For example, $f(t, x) = |x - 1|$ fails (Z) at the level $1$, but it is Lipschitz, so its solutions are unique; $f(t, x) = x$ fails (P) at $(0, 0)$, and is Lipschitz too.

(P) does not ask for positivity just below $\xi$. Let $C := \lbrace 0 \rbrace \cup \lbrace -1/n : n \ge 1 \rbrace$. For $x' = \mathrm{dist}(x, C)^{1/3}$, a solution from $(0, -2)$ crosses each level of $C$, where the field vanishes, and reaches $0$ at a finite time $\tau$, as $\sum_n n^{-4/3} < \infty$. Now let $f(t, x) := \mathrm{dist}(x, C)^{1/3} + (t - \tau)^+$. Then $\zeta \le \tau$ at every level, so (Z) holds wherever Theorem 1 uses it ([hypotheses.md](hypotheses.md)), and (P) holds at $(\tau, 0)$, a start that a solution reaches; but $f(\tau, \cdot)$ vanishes at levels just below $0$. Nor does (P) ask for positivity at almost every level: in the motivating example below with $v = 0$, $f(0, \cdot) < 0$ on a set of positive measure in every interval $(-\delta, 0)$, for almost every path, and (P) holds.

Another condition also gives uniqueness: $f(\tau, \cdot) \ge 0$ on a set of positive measure in every interval $(\xi - \delta, \xi)$, with blocked above. Step 3 then uses Sard's theorem, as Step 4 does. It does not read the zero path alone.

## The motivating example

Let $X$ be a square-root diffusion, $dX = \kappa(\theta - X)\ dt + \sigma \sqrt{X}\ dW$ with $X_0 = v$. Its integral $x(t) := \int_0^t X_s\ ds$ solves

$$x' = v + \kappa(\theta t - x) + \sigma w(x), \qquad x(0) = 0,$$

for a Brownian path $w$ ([Caballero et al. 2013](#caballero2013lamperti)). For $\kappa\theta > 0$ the field is strictly increasing in time, so $\zeta$ is continuous and (Z) holds. (P) holds at $(0, 0)$: for $v > 0$, $f(0, 0) = v > 0$; for $v = 0$ and $\kappa, \sigma > 0$, $\zeta(0) = 0$, and $f(0, y) = -\kappa y + \sigma w(y) > 0$ wherever $w(y) \ge 0$, which for almost every path happens at levels arbitrarily close below $0$. So the solution is unique, and Result 2 applies to it. Its fast-reversion limit is in [fast-reversion.md](fast-reversion.md), and its links to other work in [literature.md](literature.md).

## References

<!-- references: written by scripts/references.py; do not edit -->

<a id="caballero2013lamperti" name="caballero2013lamperti"></a>M. Emilia Caballero, José Luis Pérez Garmendia and Gerónimo Uribe Bravo (2013). A Lamperti-type representation of continuous-state branching processes with immigration. *The Annals of Probability* 41, 1585–1627. [doi:10.1214/12-aop766](https://doi.org/10.1214/12-aop766)

<a id="fjordholm2018sharp" name="fjordholm2018sharp"></a>Ulrik Skre Fjordholm (2018). Sharp uniqueness conditions for one-dimensional, autonomous ordinary differential equations. *Comptes Rendus Mathématique* 356, 916–921. [doi:10.1016/j.crma.2018.07.008](https://doi.org/10.1016/j.crma.2018.07.008)
