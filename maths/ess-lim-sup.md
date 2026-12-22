# (Z): the zero path equals its essential upper limit

Notation is in [setting.md](setting.md). (Z) is the hypothesis of Result 1 that reads every level, and the only one needed at starts that a solution reaches. This file says what (Z) means, how it looks, what it gives, and where the same notion appears in other work.

## The condition

The *essential upper limit* of $\zeta$ at a level $x$ is

$$\mathrm{ess\ lim\ sup}_{y \to x}\ \zeta(y) := \lim_{\delta \to 0}\ \mathrm{ess\ sup}\ \lbrace \zeta(y) : 0 < |y - x| < \delta \rbrace,$$

where the essential supremum over a set of levels is the least $s$ with $\zeta \le s$ at almost every level of the set. It is the upper limit with null sets of levels ignored: changing $\zeta$ on a null set does not change it.

**(Z)** At every level $x$, $\zeta(x)$ equals the essential upper limit of $\zeta$ at $x$.

As $\zeta$ is upper semicontinuous, $\zeta(x)$ is never below its essential upper limit. So (Z) at $x$ says: for every time $s < \zeta(x)$, the levels near $x$ that are still blocked after time $s$, where $\zeta > s$, have positive measure in every interval around $x$.

There is a second way to say it. Among the upper semicontinuous functions that equal $\zeta$ at almost every level, there is a smallest one: $\zeta^\sharp$, the essential upper limit of $\zeta$ as a function of $x$. (Z) says that $\zeta = \zeta^\sharp$. So a zero path with (Z) is fixed by its values at almost every level, and it holds nothing more.

*Proof.* $\zeta^\sharp$ is upper semicontinuous, and it does not change when $\zeta$ changes on a null set. So for every upper semicontinuous $h$ equal to $\zeta$ almost everywhere, $h \ge h^\sharp = \zeta^\sharp$. Also $\zeta^\sharp = \zeta$ almost everywhere: for each rational $q$, every level where $\zeta^\sharp < q \le \zeta$ has an interval around it in which $\zeta < q$ at almost every level, so these levels form a null set. ∎

## In pictures

![Five zero paths and a field: (Z) holds for a continuous zero path, at a jump and at thick teeth; it fails at a hair and at accumulating hairs; at a hair, two solutions](../figures/ess_lim_sup.svg)

Each panel shades the set $\lbrace f \le 0 \rbrace$, the points with $t \le \zeta(x)$; time runs across, and levels up. (Z) fails at a level exactly where this set has a *hair*: a part that sticks out to the right and that no set of levels of positive measure follows. In the top row (Z) holds: where $\zeta$ is continuous, at a jump (the level of the jump takes the larger of the two one-sided limits), and where teeth of positive width accumulate at a level. In the bottom row it fails: at one raised level, and at hairs that accumulate at a level, where it fails too. The last panel of the top row and the middle panel of the bottom row differ only in the widths of the teeth.

Measure matters, not shape. Let $\zeta := 1$ on a Cantor set and $-\infty$ elsewhere. If the Cantor set has positive measure near each of its points, as a fat Cantor set does, (Z) holds; for the middle-thirds Cantor set, which is null, (Z) fails at each of its points. The two sets look alike.

## Why null sets of levels do not block

To rise through a level where $f \le 0$, a solution must stand still there for an instant: its derivative vanishes at the time it reaches the level. The levels at which a $C^1$ path stands still, its critical values, form a null set (Sard's theorem in one dimension). So a solution can rise through a null set of blocked levels, but not through a set of positive measure.

At a hair, this leaves a choice. Between the essential upper limit and $\zeta(x)$, the level $x$ is blocked, but almost every level near it is open. A solution that reaches $x$ in this time may wait there, where $f = 0$, or cross at once. The last panel shows both, for $f(t, x) = |x - 1/2|^{1/2} + (t - 2.2)^+$: the field vanishes like a square root at the hair, so crossing takes finite time. For every hair, [Theorem 1′](uniqueness.md#p-and-z-are-sharp) builds such a field. (Z) removes every hair, and with it the choice.

## What (Z) gives

A solution *reaches* a start $(\tau, \xi)$ *from below* if it is defined on an interval $[t_0, \tau]$ with $t_0 < \tau$, and $\varphi(t_0) < \varphi(\tau) = \xi$: it comes from an earlier time and a lower level.

**Proposition 3.** Let $\zeta$ be the zero path of a time-monotone field. These are equivalent:

1. (Z) holds at every level;
2. every time-monotone field with zero path $\zeta$ has unique solutions from each start where it is positive;
3. every time-monotone field with zero path $\zeta$ has unique solutions from each start that one of its solutions reaches from below.

*Status:* 1 ⇒ 2, 1 ⇒ 3 and 2 ⇒ 1 are proved in Lean; 3 ⇒ 2 is classical.

*Proof.* 1 ⇒ 3: at such a start, (P) holds ([Proposition 1](uniqueness.md#starts-reached-from-below)), so Theorem 1 applies; in Lean, `uniqueness_of_reaches`. 1 ⇒ 2: (P) holds where $f > 0$, and Theorem 1 applies; in Lean, `uniqueness_of_pos`. 2 ⇒ 1: if (Z) fails, Theorem 1′, part 1, gives a field with zero path $\zeta$ and two solutions from a start where it is positive. 3 ⇒ 2: a start where $f > 0$ is reached from below: a solution through it, continued back in time by Peano's theorem, is below $\xi$ just before $\tau$. ∎

So (Z) is exactly the condition on $\zeta$ for unique solutions from every start that a solution reaches. Starts that no solution reaches also need (P) ([starting-points.md](starting-points.md)). Which starts on the zero path are reached is studied for the motivating example in [motivating-example.md](motivating-example.md).

## In other work

**Versions of a function in potential theory.** A superharmonic function equals, at every point, the essential lower limit of its values nearby. This formula picks the lower semicontinuous version of a weak supersolution, and it is how such functions are made pointwise defined; for supersolutions of the $p$-parabolic equation, see [Kinnunen and Lindqvist 2006](#kinnunen2006pointwise). (Z) is the upper form of the same choice: $\zeta = \zeta^\sharp$.

**Filippov solutions.** For an equation whose right-hand side is discontinuous in the state, Filippov replaces the value at a point by the closed convex hull of the values nearby, with null sets ignored ([Filippov 1988](#filippov1988differential)). For a scalar function, this is the interval between its essential lower and upper limits. (Z) asks that $\zeta$ equal the upper end of its own interval.

**Normal semicontinuous functions.** An upper semicontinuous function is *normal* if it equals the upper envelope of its lower envelope ([Dilworth 1950](#dilworth1950normal)). This is the topological form of (Z), with open sets in place of sets of positive measure, and it is stronger. If $\zeta$ is normal and $\zeta(x) > s$, then $\zeta > s$ on open intervals arbitrarily close to $x$, so (Z) holds. The function equal to $1$ on a fat Cantor set and $0$ elsewhere satisfies (Z), but it is not normal: its lower envelope is $0$.

**Uniqueness for ordinary differential equations.** We have not found (Z), or the zero path, in work on uniqueness for ordinary differential equations. The nearest conditions are a continuous zero path ([McCrickerd 2021](#mccrickerd2021spatially)) and the sharp criterion for autonomous fields, which reads how fast $f$ vanishes, not only where ([Fjordholm 2018](#fjordholm2018sharp)). Other prior work is in [literature.md](literature.md). This search is not complete, and pointers are welcome.

## References

<!-- references: written by scripts/references.py; do not edit -->

<a id="dilworth1950normal" name="dilworth1950normal"></a>R. P. Dilworth (1950). The normal completion of the lattice of continuous functions. *Transactions of the American Mathematical Society* 68, 427–438. [doi:10.1090/S0002-9947-1950-0034822-9](https://doi.org/10.1090/S0002-9947-1950-0034822-9)

<a id="filippov1988differential" name="filippov1988differential"></a>A. F. Filippov (1988). *Differential Equations with Discontinuous Righthand Sides*. Kluwer. [doi:10.1007/978-94-015-7793-9](https://doi.org/10.1007/978-94-015-7793-9)

<a id="fjordholm2018sharp" name="fjordholm2018sharp"></a>Ulrik Skre Fjordholm (2018). Sharp uniqueness conditions for one-dimensional, autonomous ordinary differential equations. *Comptes Rendus Mathématique* 356, 916–921. [doi:10.1016/j.crma.2018.07.008](https://doi.org/10.1016/j.crma.2018.07.008)

<a id="kinnunen2006pointwise" name="kinnunen2006pointwise"></a>Juha Kinnunen and Peter Lindqvist (2006). Pointwise behaviour of semicontinuous supersolutions to a quasilinear parabolic equation. *Annali di Matematica Pura ed Applicata* 185, 411–435. [doi:10.1007/s10231-005-0160-x](https://doi.org/10.1007/s10231-005-0160-x)

<a id="mccrickerd2021spatially" name="mccrickerd2021spatially"></a>Ryan McCrickerd (2021). On spatially irregular ordinary differential equations and a pathwise volatility modelling framework. PhD thesis, Imperial College London. [doi:10.25560/92202](https://doi.org/10.25560/92202)
