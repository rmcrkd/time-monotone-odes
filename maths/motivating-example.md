# The motivating example

Notation is in [setting.md](setting.md), and the hypotheses in [hypotheses.md](hypotheses.md). This file gives the example and its uniqueness, and asks which of its starts on the zero path a solution reaches from below, that is, which have a real past.

## The equation

Let $X$ be a square-root diffusion, $dX = \kappa(\theta - X)\ dt + \sigma \sqrt{X}\ dW$ with $X_0 = v$. Its integral $x(t) := \int_0^t X_s\ ds$ solves

$$x' = v + \kappa(\theta t - x) + \sigma w(x), \qquad x(0) = 0,$$

for a Brownian path $w$ ([Caballero et al. 2013](#caballero2013lamperti)). The equation makes sense for every continuous $w$; with a Riemann–Liouville fractional Brownian motion of Hurst index $H$ in place of the Brownian path, it gives a rough ($H < 1/2$) or smooth ($H > 1/2$) variant. Let $\kappa\theta > 0$ and $\sigma > 0$, and write $a := \kappa\theta$. Then

$$f(t, x) = a\big(t - \zeta(x)\big), \qquad \zeta(x) = \big(\kappa x - \sigma w(x) - v\big)/a.$$

The field is strictly increasing in time, so $\zeta$ is continuous and (Z) holds. For $v > 0$, $f(0, 0) = v > 0$, so the solution is unique ([Theorem 1](uniqueness.md#statement)), and Result 2 applies to it. Its fast-reversion limit is in [fast-reversion.md](fast-reversion.md), and its links to other work in [literature.md](literature.md).

## Which starts on the zero path are reached

At a start where $f > 0$, (Z) alone gives uniqueness, and the start is reached ([Proposition 3](ess-lim-sup.md#what-z-gives)). The question is the zero path, where $X = 0$. Fix a level $\xi$, let $\tau := \zeta(\xi)$, and let

$$g(u) := \zeta(\xi) - \zeta(\xi - u), \qquad u > 0,$$

the time by which the zero path at the depth $u$ below $\xi$ comes before $\tau$.

**Proposition 4.** Let $f(t, x) = a(t - \zeta(x))$ with $a > 0$ and $\zeta$ continuous.

1. If a solution reaches $(\tau, \xi)$ from below, then $g > 0$ on an interval $(0, \varepsilon)$, and there

$$\int_0^u \frac{dv}{g(v)} \le a\ g(u).$$

2. If $g(u) \ge C u^\alpha$ on an interval $(0, \varepsilon)$, with $C > 0$, and either $\alpha < 1/2$, or $\alpha = 1/2$ and $aC^2 > 8$, then a solution reaches $(\tau, \xi)$ from below.

*Status:* proved on paper (below); not yet checked independently; not in Lean.

So $\zeta$ must have a strict local maximum from the left at $\xi$, and fall away fast enough below it. If $g(u) \le C u^\beta$ with $\beta > 1/2$, part 1 fails for small $u$, as the integral is at least $u^{1 - \beta}/(C(1 - \beta))$; then no solution reaches the start. The exponent $1/2$ is critical: there, the constant decides.

*Proof.* Part 1. Let $\varphi$ reach $(\tau, \xi)$ from $(t_0, x_0)$. At a time $t < \tau$, the field on the level $\xi$ is $a(t - \tau) < 0$, so $\varphi < \xi$ on $[t_0, \tau)$. Take $y \in (x_0, \xi)$, and let $s$ be the last time with $\varphi(s) = y$. Then $\varphi'(s) \ge 0$, so $\zeta(y) \le s < \tau$, and $g(\xi - y) \ge \tau - s > 0$. After $s$, $\varphi' \le a(\tau - \zeta(\varphi)) = a\ g(\xi - \varphi)$, so $\varphi$ needs at least $\int_y^\xi dz / (a\ g(\xi - z))$ to climb from $y$ to $\xi$. This time is at most $\tau - s \le g(\xi - y)$.

Part 2. In terms of the depth $u(r) := \xi - \varphi(\tau - r)$, a solution satisfies $du/dr = a(g(u) - r)$. Take $p := 1/(1 - \alpha)$ and $\psi(r) := b r^p$. If $\alpha < 1/2$, then $p - 1 = p\alpha < 1$, and $\psi' = bp\ r^{p-1} < a(C b^\alpha r^{p\alpha} - r)$ for small $r$, once $b^{1 - \alpha} < aC/p$. If $\alpha = 1/2$, then $p = 2$, and $2br < a(C\sqrt b - 1)r$ for some $b > 0$ exactly when $aC^2 > 8$. In both cases $\psi' < a(g(\psi) - r)$ on some $(0, r_1]$. Let $\varphi$ solve the equation from $(\tau - r_1, \xi - \psi(r_1))$ (Peano). Where $u = \psi$, $u - \psi$ increases in $r$, so going forward in time, $u$ cannot pass above $\psi$: $u \le \psi$ on $(0, r_1]$. And $u > 0$ there, as the field on the level $\xi$ is negative before $\tau$. So $\varphi$ stays below $\xi$ before $\tau$, and $\varphi(\tau) = \xi$. ∎

## In the example

Here $g(u) = \big(\kappa u + \sigma(w(\xi - u) - w(\xi))\big)/a$. So the question is how $w$ rises from its value at $\xi$ as one goes down from $\xi$. Each statement below is proved on paper, from Proposition 4 and the cited results; none is checked independently.

1. *Smooth paths: never.* If $w$ is Hölder of an order $\beta > 1/2$ near $\xi$, no solution reaches $(\zeta(\xi), \xi)$, for any $v$, $\kappa$, $\theta$, $\sigma$. A Riemann–Liouville fractional Brownian motion with $H > 1/2$ is, almost surely, Hölder of every order below $H$ (Kolmogorov's continuity theorem); so no start on its zero path is reached.
2. *Rough paths: wherever $w$ rises fast enough.* If $w(\xi - u) - w(\xi) \ge c u^\alpha$ for small $u$, with $c > 0$ and $\alpha < 1/2$, the start is reached, for any parameters. For $H < 1/2$ we expect this at the one-sided minima of $w$, where it rises like $u^H$; we have not proved it.
3. *Brownian paths: critical.* The start is reached if $w(\xi - u) - w(\xi) \ge c\sqrt u$ for small $u$, with $c^2 > 8\kappa\theta/\sigma^2$. By Lévy's modulus of continuity, $g(v) \le C\sqrt{v \log(1/v)}$ for small $v$, at every level ([Mörters and Peres 2010](#morters2010brownian)). So part 1 needs $g(u) \ge c_1 \sqrt{u / \log(1/u)}$ for small $u$, with some $c_1 > 0$.
4. *A typical minimum is not reached.* Fix $0 \le \ell < r$, and let $\xi$ be the level in $[\ell, r]$ at which $w$ is least. Seen from $\xi$ downward, $w$ rises like a three-dimensional Bessel process ([Denisov 1984](#denisov1984random); [Imhof 1984](#imhof1984density)). Such a process falls below $c\sqrt{u / \log(1/u)}$ at arbitrarily small $u$, for every $c > 0$ ([Dvoretzky and Erdős 1951](#dvoretzky1951some), with time inversion). So, almost surely, no solution reaches $(\zeta(\xi), \xi)$, whatever the parameters.
5. *The Feller condition.* From a fixed start $(\tau_0, \xi_0)$ with $f > 0$, the derivative of the solution is a square-root diffusion with the same $\kappa$, $\theta$, $\sigma$, started at $f(\tau_0, \xi_0)$: apply the representation above to $w(\xi_0 + \cdot) - w(\xi_0)$, which is a Brownian path independent of $w$ on $[0, \xi_0]$. The solution is on the zero path exactly when this derivative is $0$. With $\kappa > 0$, almost surely it is $0$ at some time if $2\kappa\theta < \sigma^2$, and never if $2\kappa\theta \ge \sigma^2$ ([Feller 1951](#feller1951two)).

So with Brownian $w$, a real past at a level needs more than a minimum of $w$ from the left: $w$ must rise from it at least like $\sqrt{u / \log(1/u)}$ (item 3), which a typical minimum does not do (item 4). Solutions reach such levels exactly when the Feller condition fails (item 5). Which levels these are, and how $w$ looks near them, is open.

## A start with no past

For $v = 0$, the start $(0, 0)$ is on the zero path. Below the level $0$, $w$ is not part of the model, so whether $(0, 0)$ is reached depends on how $w$ is extended there. If it is extended by an independent Brownian path, then $\sigma w(-u) < -\kappa u$ for arbitrarily small $u$, so $g$ takes negative values arbitrarily close to $0$, and by part 1 no solution reaches $(0, 0)$. Theorem 1 then also needs (P), which holds: $f(0, y) > 0$ wherever $w(y) > \kappa y/\sigma$, which happens at levels arbitrarily close below $0$. If instead the start has a real past, for example if $X$ is observed from a time at which it is $0$, then the start is reached, and (Z) alone gives uniqueness.

## References

<!-- references: written by scripts/references.py; do not edit -->

<a id="caballero2013lamperti" name="caballero2013lamperti"></a>M. Emilia Caballero, José Luis Pérez Garmendia and Gerónimo Uribe Bravo (2013). A Lamperti-type representation of continuous-state branching processes with immigration. *The Annals of Probability* 41, 1585–1627. [doi:10.1214/12-aop766](https://doi.org/10.1214/12-aop766)

<a id="denisov1984random" name="denisov1984random"></a>I. V. Denisov (1984). A random walk and a Wiener process near a maximum. *Theory of Probability and its Applications* 28, 821–824. [doi:10.1137/1128082](https://doi.org/10.1137/1128082)

<a id="dvoretzky1951some" name="dvoretzky1951some"></a>A. Dvoretzky and P. Erdős (1951). Some problems on random walk in space. Proceedings of the Second Berkeley Symposium on Mathematical Statistics and Probability, 353–368. [doi:10.1525/9780520411586-026](https://doi.org/10.1525/9780520411586-026)

<a id="feller1951two" name="feller1951two"></a>William Feller (1951). Two singular diffusion problems. *Annals of Mathematics* 54, 173–182. [doi:10.2307/1969318](https://doi.org/10.2307/1969318)

<a id="imhof1984density" name="imhof1984density"></a>J.-P. Imhof (1984). Density factorizations for Brownian motion, meander and the three-dimensional Bessel process, and applications. *Journal of Applied Probability* 21, 500–510. [doi:10.2307/3213612](https://doi.org/10.2307/3213612)

<a id="morters2010brownian" name="morters2010brownian"></a>Peter Mörters and Yuval Peres (2010). *Brownian Motion*. Cambridge University Press. [doi:10.1017/CBO9780511750489](https://doi.org/10.1017/CBO9780511750489)
