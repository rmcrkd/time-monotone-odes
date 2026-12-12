# Examples and counterexamples

Notation and hypotheses are in [setting.md](setting.md). Each claim below is checked on paper; none is in Lean yet.

## How (Z) holds and fails

Let $G(t) := \min(t, 1) + (t - 2)^+$, which pauses at the value $1$ for $t \in [1, 2]$, and let $f(t, x) := G(t) - m(x)$ with $m$ continuous. The field is time-monotone, and $f(\cdot, x)$ vanishes on a time interval exactly when $m(x) = 1$; there $\zeta(x) = 2$. How $m$ passes through the value $1$ decides (Z) at such a level. Put $r(x) := \mathrm{sgn}(x - 1)\ |x - 1|^{1/2}$, so that $f$ is not Lipschitz in $x$ at the level $1$.

| $m$ near $x = 1$ | $\zeta$ near $1$ | (Z) at $1$ |
| --- | --- | --- |
| $1 + r$ | a step: below $1$ on the left, above $2$ on the right | holds |
| $1 + r$ on the left, $1 + r(x) \cos(\log(x - 1))$ on the right | on the right, oscillates between values below $1$ and values above $2$ | holds |
| $1 - \lvert x - 1 \rvert^{1/2}$, a cusp | $\zeta(1) = 2$, and $\zeta < 1$ at the other levels near $1$ | fails |

The [uniqueness figure](../figures/uniqueness.svg) shows these three cases in one field, and a fourth: a spike of $\zeta$ that is continuous, where (Z) holds. In the last case of the table, start at $(1, 1)$; (P) holds. For each $s \in [1, 2]$ there is a solution which stays at the level $1$ until $s$ and then leaves it; until $t = 2$ it follows $1 + (t - s)^2/4$.

**(Z) where $\zeta$ is continuous from neither side.** Let $C \subset [1, 2]$ be a fat Cantor set: closed, nowhere dense, and of positive measure near each of its points. The autonomous field $f(t, x) := \mathrm{dist}(x, C)^{1/2}$ is time-monotone, and (P) holds at the start $(0, 0)$. Its zero path is $+\infty$ on $C$ and $-\infty$ off $C$. So (Z) holds at every level, and the solution is unique. This agrees with the classical criterion for autonomous equations ([Fjordholm 2018](#fjordholm2018sharp)).

## Each hypothesis is needed

Each field below has two different solutions from $(0, 0)$.

- **Without (Z).** $f(t, x) = |x - 1|^{1/2}$ satisfies (P), and the level $1$ is flat for all time. The solution $1 - (1 - t/2)^2$ reaches the level at $t = 2$. It may stay there for any length of time, and then follow $1 + (t - s)^2/4$.
- **Without (P).** For $f(t, x) = \sqrt{x \vee 0}$, the classical $x' = \sqrt{x}$, the solutions $0$ and $t^2/4$ both exist. Strict increase in time does not replace (P): $f(t, x) := t - 3\sqrt{-x}$ for $x \le 0$ and $t + x$ for $x \ge 0$ is strictly increasing in time, so (Z) holds, but $f(0, \cdot) < 0$ below the start. Both $-t^2$ and $e^t - 1 - t$ are solutions.
- **Without (N).** $f(t, x) = 1 + \sqrt{|x - t|}$ is positive everywhere. With $y = x - t$ the equation becomes $y' = \sqrt{|y|}$, which has many solutions.

## "Needed" and "sharp"

The list above shows that no hypothesis can be removed: without it, some field has two solutions. Sharpness ([Theorem 1′](uniqueness.md#z-is-sharp)) is stronger, and is proved for (Z) only. Let (Z) fail at one level, in any way. Then some field with the same zero path has two solutions. So a condition on $\zeta$ alone that gives uniqueness for every field with that zero path, from every start with (P), implies (Z) at every level.

(Z) is not necessary for a given field. For example, $f(t, x) = |x - 1|$ fails (Z) at the level $1$, but it is Lipschitz, so its solutions are unique.

(P) is sharp ([Proposition 1](uniqueness.md#the-start)): where it fails, no solution arrives from below. Positivity just below $\xi$ would exclude some starts that are reached. Let $C := \lbrace 0 \rbrace \cup \lbrace -1/n : n \ge 1 \rbrace$. For $x' = \mathrm{dist}(x, C)^{1/3}$, a solution from $(0, -2)$ crosses each level of $C$, where the field vanishes, and reaches $0$ at a finite time $\tau$, as $\sum_n n^{-4/3} < \infty$. Now let $f(t, x) := \mathrm{dist}(x, C)^{1/3} + (t - \tau)^+$. Then $\zeta \le \tau$ at every level, so (Z) holds, and (P) holds at $(\tau, 0)$, but $f(\tau, \cdot)$ vanishes at levels just below $0$.

Forward uniqueness alone needs less below $\xi$: it is enough that $f(\tau, \cdot) \ge 0$ on a set of positive measure in every interval $(\xi - \delta, \xi)$, if (Z) at $\xi$ is read from the right only, which is then a stronger condition. Step 3 then uses Sard's theorem, as Step 4 does. No solution reaches the starts that this adds from below.

## The motivating example

Let $X$ be a square-root diffusion, $dX = \kappa(\theta - X)\ dt + \sigma \sqrt{X}\ dW$ with $X_0 = v$. Its integral $x(t) := \int_0^t X_s\ ds$ solves

$$x' = v + \kappa(\theta t - x) + \sigma w(x), \qquad x(0) = 0,$$

for a Brownian path $w$ ([Caballero et al. 2013](#caballero2013lamperti)). For $\kappa\theta > 0$ the field is strictly increasing in time, so $\zeta$ is continuous and (Z) holds. For $v > 0$, (P) holds. So the solution is unique, and Result 2 applies to it. For its links to the fast-reversion limit, see [literature.md](literature.md).

## References

<!-- references: written by scripts/references.py; do not edit -->

<a id="caballero2013lamperti" name="caballero2013lamperti"></a>M. Emilia Caballero, José Luis Pérez Garmendia and Gerónimo Uribe Bravo (2013). A Lamperti-type representation of continuous-state branching processes with immigration. *The Annals of Probability* 41, 1585–1627. [doi:10.1214/12-aop766](https://doi.org/10.1214/12-aop766)

<a id="fjordholm2018sharp" name="fjordholm2018sharp"></a>Ulrik Skre Fjordholm (2018). Sharp uniqueness conditions for one-dimensional, autonomous ordinary differential equations. *Comptes Rendus Mathématique* 356, 916–921. [doi:10.1016/j.crma.2018.07.008](https://doi.org/10.1016/j.crma.2018.07.008)
