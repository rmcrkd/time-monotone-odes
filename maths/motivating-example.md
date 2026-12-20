# The motivating example

Notation is in [setting.md](setting.md), and the hypotheses in [hypotheses.md](hypotheses.md). This file gives the example and its uniqueness, and asks which of its starts on the zero path a solution reaches from below, that is, which have a real past. The answer is stated first for every continuous path, without probability, and then applied to Brownian paths.

## The equation

Let $V$ be a square-root diffusion, $dV = \kappa(\theta - V)\ dt + \sigma \sqrt{V}\ dW$ with $V_0 = v$. Its integral $x(t) := \int_0^t V_s\ ds$ solves

$$x' = v + \kappa(\theta t - x) + \sigma w(x), \qquad x(0) = 0,$$

for a Brownian path $w$ ([Caballero et al. 2013](#caballero2013lamperti)). The equation makes sense for every continuous $w$, for example a rougher or smoother path than a Brownian one. Let $\kappa, \theta, \sigma > 0$, and write $a := \kappa\theta$. Then

$$f(t, x) = a\big(t - \zeta(x)\big), \qquad \zeta(x) = \big(\kappa x - \sigma w(x) - v\big)/a.$$

The field is strictly increasing in time, so $\zeta$ is continuous and (Z) holds. For $v > 0$, $f(0, 0) = v > 0$, so the solution is unique ([Theorem 1](uniqueness.md#statement)), and Result 2 applies to it. Its fast-reversion limit is in [fast-reversion.md](fast-reversion.md), and its links to other work in [literature.md](literature.md).

Along a solution $\varphi$, the variance is its speed, $V = \varphi' = f(t, \varphi)$. It is $0$ exactly where the solution meets the zero path.

## Arrivals on the zero path

In this section $f(t, x) = a(t - \zeta(x))$, with $a > 0$ and $\zeta$ continuous. Fix a level $\xi$, and let

$$g(u) := \zeta(\xi) - \zeta(\xi - u), \qquad u > 0,$$

the time by which the zero path at the depth $u$ below $\xi$ comes before $\zeta(\xi)$. Say that $\xi$ *admits an arrival* if a solution reaches $(\zeta(\xi), \xi)$ from below.

**Proposition 4.** The level $\xi$ admits an arrival if and only if, for some $\varepsilon > 0$, there is a measurable $V \ge 0$ on $(0, \varepsilon)$ with

$$V(u) + a \int_0^u \frac{dv}{V(v)} \le a\ g(u) \qquad \text{for } 0 < u < \varepsilon.$$

*Status:* proved on paper (below); not yet checked independently; not in Lean.

$V$ is a *witness*: a speed at which the solution could arrive. The integral is the time the solution needs to climb the last $u$ of levels, and the zero path at the depth $u$ opens $g(u)$ before $\zeta(\xi)$. So the inequality says: the solution can climb in time, and its speed $V = a(g - \text{time})$ stays non-negative. The speed of an arriving solution, as a function of the depth, is a witness. Two simple tests follow.

1. *Necessary:* $\int_0^u dv/g(v) \le a\ g(u)$ for small $u$, as $V \le a g$. So $g > 0$ near $0$: $\zeta$ has a strict local maximum from the left at $\xi$. If $g(u) \le C u^\beta$ with $\beta > 1/2$, this fails.
2. *Sharp at the critical scale:* if $g(u) \ge C\sqrt u$ for small $u$ with $aC^2 \ge 8$, then $\xi$ admits an arrival, with witness $V = \sqrt{2a u}$; if $g(u) \le C\sqrt u$ with $aC^2 < 8$, it does not. If $g(u) \ge C u^\alpha$ with $\alpha < 1/2$, it does, with witness $V = c u^\alpha$ for any $c < aC$.

So $1/2$ is the critical exponent, and at that exponent $8$ is the sharp constant. Between the two tests, the witness must follow the fluctuations of $g$; Proposition 4 is the exact statement.

*Proof.* A solution that arrives from below is strictly increasing just before it arrives (it is non-decreasing by [Theorem 1](uniqueness.md#statement), and cannot rest, as $f$ is strictly increasing in time). Let $r(u)$ be the time before $\zeta(\xi)$ at which it is at the depth $u$, and $V(u) := a(g(u) - r(u)) \ge 0$, its speed there. Where $V > 0$, $r' = 1/V$; the other depths are critical values, a null set (Sard's theorem). As $r$ is increasing, $\int_0^u dv/V \le r(u) = g(u) - V(u)/a$.

Conversely, let $V$ be a witness and $\hat r(u) := \int_0^u dv/V$, so that $g - \hat r \ge V/a$. Let $T(r)(u) := \int_0^u dv / (a(g(v) - r(v)))$. Then $T$ is increasing in $r$, and $T(\hat r) \le \hat r$. So the iterates $r_0 := 0$, $r_{n+1} := T(r_n)$ increase and stay at or below $\hat r$, and their limit solves $r = T(r)$ with $r \le \hat r$. So $r' = 1/(a(g - r))$ with $r(0) = 0$: the depth, as a function of the time $r$ before $\zeta(\xi)$, solves the equation backward in time, and is positive. This is a solution that reaches $(\zeta(\xi), \xi)$ from below.

Test 1: $V \le a g$ gives $\int_0^u dv/(a g) \le \int_0^u dv/V \le g(u)$. Test 2: with $V = c\sqrt u$, the left side is $(c + 2a/c)\sqrt u$, at most $aC\sqrt u$ for some $c$ exactly when $aC^2 \ge 8$. For the converse, a witness for $g$ is one for every larger $g$, so it is enough to take $g = C\sqrt u$. Then $r_n = c_n \sqrt u$ with $c_0 = 0$ and $c_{n+1} = 2/(a(C - c_n))$; the iterates stay below $g$ only if $c \mapsto 2/(a(C - c))$ has a fixed point below $C$, which needs $aC^2 \ge 8$. ∎

## The speed in level time

The witness has a meaning along every solution. Where $V > 0$, $\varphi$ is strictly increasing, so $V$ is a function of the level $y$, and time advances by $dy/V$. From the equation,

$$V(y) = V(y_0) + \sigma\big(w(y) - w(y_0)\big) - \kappa(y - y_0) + a \int_{y_0}^{y} \frac{dz}{V(z)},$$

for every continuous $w$. Conversely, a positive solution of this equation from $V(y_0) > 0$ gives a solution of $x' = f$, through $y_0$ at the time $\zeta(y_0) + V(y_0)/a$. If $V$ reaches $0$ at a level $\eta$, with $\int dz/V$ finite, then $\eta$ admits an arrival; read backward from $\eta$, $V$ is a witness with equality.

So the arrivals are the levels where the speed, run in level time, reaches $0$. The term $a \int dz/V$ pushes the speed up, the more so the smaller it is; $w$ shakes it.

![Left: a zero path from a Brownian path, and a solution that meets it again and again. Right: the variance against the level, reaching zero at the same levels](../figures/arrivals.svg)

In the figure, $w$ is a Brownian path, $\kappa = 1$, $\theta = 0.1$, $\sigma = 0.6$ and $v = 0.1$, so the Feller condition fails. The solution from $(0, 0)$ meets the zero path at the marked levels: there it arrives, and leaves again at once. Its speed, plotted against the level, is $0$ at exactly those levels.

## Brownian paths

For a Brownian path $w$, the equation of the last section is a stochastic differential equation in the level: $dV = \sigma\ dw + (a/V - \kappa)\ dy$. So $V/\sigma$ is a Bessel process of dimension $d := 1 + 2\kappa\theta/\sigma^2$, with a drift. This is the square-root diffusion seen in level time: the level is its integral, and $w$ is the Brownian motion that drives it, run in that clock. The only probability used below is two facts on Bessel processes, which the drift does not change ([Revuz and Yor 1999](#revuz1999continuous), Chapter XI). (B1) If $d \ge 2$, from a positive value it never reaches $0$. (B2) If $d < 2$, it reaches $0$, with $\int dz/V$ finite; and, from a value tending to $0$, it does so within any fixed range of levels with probability tending to $1$. Here $d < 2$ is exactly the failure of the Feller condition, $2\kappa\theta < \sigma^2$, under which the square-root diffusion reaches $0$ ([Feller 1951](#feller1951two)).

**Theorem 3.** Let $w$ be a Brownian path, $\kappa, \theta, \sigma > 0$ and $v \ge 0$. Almost surely:

1. if $2\kappa\theta < \sigma^2$, every interval of levels contains a level that admits an arrival, and every solution meets the zero path at arbitrarily late times;
2. if $2\kappa\theta \ge \sigma^2$, no level $\xi > 0$ admits an arrival;
3. in both cases, a given level does not admit an arrival, nor does the level at which $w$ is least on a given interval.

*Status:* proved on paper (below); not yet checked independently; not in Lean.

So a minimum of $w$ from the left (part 3) is not enough for a real past. The levels with a real past are those with a witness, and they lie in every interval of levels exactly when the Feller condition fails.

*Proof.* Solutions that cross a level $q$ after $\zeta(q)$ are ordered by their speed there: one that crosses later stays behind, and its speed at each later level is larger. So if one meets the zero path, every one with a smaller speed at $q$ meets it too, no later.

Part 1. Fix $\ell < r$. By (B2), the speed started at $1/n$ at the level $\ell$ reaches $0$ below $r$ with probability tending to $1$; so almost surely some $n$ gives an arrival in $(\ell, r)$. Take all rational intervals. For each rational $q$ and each integer $n$, the speed started at $n$ at $q$ reaches $0$, by (B2); by the ordering, so does every speed at $q$. Every solution later crosses each rational level above it with $f \ge 0$, and so meets the zero path again.

Part 2. Let a solution reach $(\zeta(\xi), \xi)$ from $(t_0, x_0)$. Take a rational $q \in (x_0, \xi)$, and let $s$ be the last time at $q$; then $f(s, q) \ge 0$. If $f(s, q) = 0$, the level $q$ admits an arrival, which part 3 rules out. If $f(s, q) > 0$, the speed from $q$ reaches $0$, so by the ordering so does the speed started at $1/n$ at $q$ for large $n$, which (B1) rules out. Take all rational $q$.

Part 3. These are test 1, applied at the end. At a given level $q$, $\sigma(w(q - u) - w(q)) < -\kappa u$ for arbitrarily small $u$ (law of the iterated logarithm), so $g$ is not positive near $0$. At the least point on an interval, seen downward, $w$ rises like a three-dimensional Bessel process ([Denisov 1984](#denisov1984random); [Imhof 1984](#imhof1984density)), which falls below $c\sqrt{u / \log(1/u)}$ at arbitrarily small $u$, for every $c > 0$ ([Dvoretzky and Erdős 1951](#dvoretzky1951some), with time inversion). But Lévy's modulus of continuity gives $g(v) \le C\sqrt{v \log(1/v)}$ ([Mörters and Peres 2010](#morters2010brownian)), and then test 1 needs $g(u) \ge c\sqrt{u / \log(1/u)}$ for some $c > 0$. ∎

## Other paths

If $w$ is Hölder of an order $\beta > 1/2$, for example a smooth path or a fractional Brownian motion of Hurst index above $1/2$, test 1 fails at every level: no start on the zero path has a real past, whatever the parameters. If $w(\xi - u) - w(\xi) \ge c u^\alpha$ for small $u$ with $\alpha < 1/2$, as one expects at the minima of a rougher path, test 2 gives an arrival at $\xi$, whatever the parameters. Only at the Brownian scale do the parameters decide.

## A start with no past

For $v = 0$, the start $(0, 0)$ is on the zero path. Below the level $0$, $w$ is not part of the model, so whether $(0, 0)$ is reached depends on how $w$ is extended there. If it is extended by an independent Brownian path, then by part 3 no solution reaches $(0, 0)$. Theorem 1 then also needs (P), which holds: $f(0, y) > 0$ wherever $w(y) > \kappa y/\sigma$, which happens at levels arbitrarily close below $0$. If instead the start has a real past, for example if $V$ is observed from a time at which it is $0$, then the start is reached, and (Z) alone gives uniqueness.

## References

<!-- references: written by scripts/references.py; do not edit -->

<a id="caballero2013lamperti" name="caballero2013lamperti"></a>M. Emilia Caballero, José Luis Pérez Garmendia and Gerónimo Uribe Bravo (2013). A Lamperti-type representation of continuous-state branching processes with immigration. *The Annals of Probability* 41, 1585–1627. [doi:10.1214/12-aop766](https://doi.org/10.1214/12-aop766)

<a id="denisov1984random" name="denisov1984random"></a>I. V. Denisov (1984). A random walk and a Wiener process near a maximum. *Theory of Probability and its Applications* 28, 821–824. [doi:10.1137/1128082](https://doi.org/10.1137/1128082)

<a id="dvoretzky1951some" name="dvoretzky1951some"></a>A. Dvoretzky and P. Erdős (1951). Some problems on random walk in space. Proceedings of the Second Berkeley Symposium on Mathematical Statistics and Probability, 353–368. [doi:10.1525/9780520411586-026](https://doi.org/10.1525/9780520411586-026)

<a id="feller1951two" name="feller1951two"></a>William Feller (1951). Two singular diffusion problems. *Annals of Mathematics* 54, 173–182. [doi:10.2307/1969318](https://doi.org/10.2307/1969318)

<a id="imhof1984density" name="imhof1984density"></a>J.-P. Imhof (1984). Density factorizations for Brownian motion, meander and the three-dimensional Bessel process, and applications. *Journal of Applied Probability* 21, 500–510. [doi:10.2307/3213612](https://doi.org/10.2307/3213612)

<a id="morters2010brownian" name="morters2010brownian"></a>Peter Mörters and Yuval Peres (2010). *Brownian Motion*. Cambridge University Press. [doi:10.1017/CBO9780511750489](https://doi.org/10.1017/CBO9780511750489)

<a id="revuz1999continuous" name="revuz1999continuous"></a>Daniel Revuz and Marc Yor (1999). *Continuous Martingales and Brownian Motion*, third edition. Springer. [doi:10.1007/978-3-662-06400-9](https://doi.org/10.1007/978-3-662-06400-9)
