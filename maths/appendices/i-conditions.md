# Conditions for given starts

(Z) and (C) are about every level, and the two main results use them for a whole set of starts. This file says what is needed from one start, and what the singular limit needs exactly from two sets of starts. Notation is in [1-setting.md](../1-setting.md), and the strict barrier is in [3-singular-limit.md](../3-singular-limit.md#the-bounds-without-z-and-c).

A solution from $(\tau, \xi)$ rises through the levels from $\xi$ up. So what matters to it is not $\zeta$ at each level, but how late $\zeta$ has been so far. Over the levels from $\xi$ up to $x$, the chain becomes

$$\sup_{[\xi, x)} \zeta^\ast \ \le\ \mathrm{ess\ sup}_{[\xi, x)}\ \zeta \ \le\ \sup_{[\xi, x)} \zeta.$$

The essential supremum ignores null sets of levels. Uniqueness needs the second equality, and the limit needs both, wherever the last supremum is later than $\tau$.

## Uniqueness from one start

**(M)** For every level $x > \xi$ with $\sup_{[\xi, x)} \zeta > \tau$,

$$\mathrm{ess\ sup}_{[\xi, x)}\ \zeta = \sup_{[\xi, x)} \zeta.$$

So $\zeta$ never comes to a new maximum on a null set of levels alone.

**Proposition 10.** Let $f$ be time-monotone with the zero path $\zeta$.

1. From a start of Theorem 1, (Z) gives (M).
2. From a start of Theorem 1, (M) gives uniqueness.
3. (M) is sharp: if it fails at a start, some time-monotone field with the zero path $\zeta$ has two different solutions from that start.
4. (Z) holds if and only if (M) holds from every start where $f > 0$.

*Status:* proved in Lean ([statement](#in-lean)).

**Proof.** (M) has an equivalent form. Call a level $y$ blocked at the time $s$ if $f(s, y) \le 0$, and open if not. (M) says: if a level $y \ge \xi$ is blocked until after a time $s \ge \tau$, then the levels blocked at the time $s$ have positive measure in $(\xi, x)$, for every $x > y$.

*Part 1.* If $y > \xi$, this is (Z) at $y$. Let $y = \xi$. If $f(\tau, \xi) > 0$, the level $\xi$ is not blocked after $\tau$. If a solution arrives at the start, almost every level just below $\xi$ is open at the time $\tau$ ([Proposition 1](c-other-starts.md#which-starts-have-p)), so (Z) at $\xi$ gives blocked levels just above it.

*Part 2.* Suppose that a solution $\varphi$ is above a level $y \ge \xi$ that is still blocked at the time $t$. At some earlier time $m$ it was already above $y$, and it had passed almost every level of $(\xi, \varphi(m))$ at a point where $f > 0$ ([2-uniqueness.md](../2-uniqueness.md#proof), Step 4). By (N), these levels are open at the time $m$, against (M). So every solution is within the bounds, where solutions are unique (Step 2 there).

*Part 3.* If (M) fails, a level $y \ge \xi$ is blocked until after a time $s \ge \tau$ at which almost every level of $(\xi, x)$ is open, for some $x > y$. Take the field $g$ in the proof of [Theorem 1′](../2-uniqueness.md#z-is-sharp), with the term in $h$ multiplied by a large constant. Then one solution from $(\tau, \xi)$ passes the level $y$ before the time $\zeta(y)$, and another stays at or below it.

*Part 4.* One direction is part 1. For the other, let (Z) fail at a level $x$, and let $\tau$ be between the essential upper limit of $\zeta$ at $x$ and $\zeta(x)$. Almost every level near $x$ is open at the time $\tau$. From one of them just below $x$, (M) fails. ∎

## The limit from one start

*The barriers agree* from a start if $\overline\varphi^\ast(t) = \overline{\varphi}(t+)$ for every $t \ge \tau$: the strict barrier is the right-continuous version of the barrier.

**Proposition 11.** Let $f$ be time-monotone. The barriers agree from a start if and only if, for every level $x > \xi$ with $\sup_{[\xi, x)} \zeta > \tau$,

$$\sup_{[\xi, x)} \zeta^\ast = \sup_{[\xi, x)} \zeta.$$

If $f(\tau, \xi) \ge 0$, this is also equivalent to the limit: for every family $f_\varepsilon \to f$, the solutions tend to the barrier at every time $t > \tau$ at which it is continuous.

*Status:* proved in Lean ([statement](#in-lean)).

By the chain, (M) follows. So from a start of Theorem 1, if the barriers agree, solutions are unique. The converse is not true: $(1 - x)^+ - (x - 2)^+$ from $(0, 0)$ has (M), but its barriers are $1$ and $2$.

**Proof.** Both conditions say: if $f(t, y) \le 0$ for some $y \ge \xi$ and $t > s \ge \tau$, then for every $x > y$, $f(s, \cdot) < 0$ at some level of $[\xi, x)$. If the barriers agree, Steps 2, 4 and 5 of the [proof of Theorem 2](../3-singular-limit.md#proof-of-theorem-2) give the limit. For the converse, let them not agree at the time $s$, and let $f_\varepsilon := f + \sqrt{\varepsilon}$; solutions within the bounds exist ([2-uniqueness.md](../2-uniqueness.md#statement)). As $\lbrace f < 0 \rbrace$ is open, $\overline{\varphi}(s+) \le \overline\varphi^\ast(s)$ always. Take $M$ strictly between the two. Then $f(s, \cdot) \ge 0$ on $[\xi, M]$, and by (N) also at later times. So the solutions for $f + \sqrt{\varepsilon}$ rise there at speed at least $1/\sqrt{\varepsilon}$, and pass $M$ just after $s$. But $\overline{\varphi} < M$ just after $s$, also at times at which it is continuous. ∎

## From many starts

**Proposition 12.** Let $f$ be time-monotone.

1. The limit holds for every family, from every start of Theorem 1, if and only if (Z) holds, and (C) holds at the levels where $\zeta$ is larger than at all levels just below.
2. The limit holds for every family, from every start with $f(\tau, \xi) \ge 0$, if and only if at every level $x$,

$$\limsup_{y \to x,\ y \ge x} \zeta^\ast(y) = \zeta(x).$$

Here the limit is that of Proposition 11. In part 2, there is also a non-decreasing maximal solution of $x' = f(t, x)$ from every such start, and any two non-decreasing solutions agree wherever both are defined. The condition in part 2 gives (Z) and (C), and it holds if $f$ is strictly increasing in time.

*Status:* proved in Lean ([statement](#in-lean)).

- **(C) is not needed at every level.** For $f(t, x) = \max(t, 0)$, $\zeta = 0$ and $\zeta^\ast = -\infty$, so (C) fails at every level. But $\zeta$ has no level as in part 1, and where $f > 0$, the barrier is infinite. Part 1 is for a given field. Theorem 2 asks a little more, for a condition that is the same at all levels.
- **Where $f = 0$ at the start, (Z) and (C) are not enough.** For $f(t, x) = \max(t - 1, x)$ they hold, as $\zeta = 1$ at the levels $x \le 0$ and $\zeta = -\infty$ above. But from $(0, 0)$, the barrier is $0$ until the time $1$, while the strict barrier is infinite. The levels where $f < 0$ are below the start, and part 2 does not count them.

**Proof.** *Part 1.* Let the conditions hold. If $s \ge \tau$ and a level $y \ge \xi$ is blocked until after $s$, take a level $\eta \le \xi$ with $f(\tau, \eta) > 0$ and $f(\tau, \cdot) \ge 0$ on $[\eta, \xi)$: $\xi$ itself, or a level just below it if a solution arrives ([Proposition 1](c-other-starts.md#which-starts-have-p)). Let $z$ be the first level of $[\eta, y]$ at which $\zeta$ takes its maximum over $[\eta, y]$. As $\zeta(\eta) < \tau$, $z > \eta$, and $z$ is a level as in part 1. So $f(s, \cdot) < 0$ at levels arbitrarily close to $z$, and these are not in $[\eta, \xi)$. So the barriers agree, by the first line of the last proof. For the converse, let $y$ be a level as in part 1, and $s < \zeta(y)$. From levels $\xi$ just below $y$, and a time $\tau \ge s$ between $\zeta(\xi)$ and $\zeta(y)$, the barriers agree, so $f(\tau, \cdot) < 0$ at a level between $\xi$ and a level just above $y$, and by (N) also $f(s, \cdot) < 0$ there. So both equalities hold at $y$. And (Z) at these levels gives (Z) at every level, by part 4 of Proposition 10 and the choice of $z$ above.

*Part 2.* The condition says that for $s < \zeta(y)$, $f(s, \cdot) < 0$ at some level of $[y, x)$, for every $x > y$. So the barriers agree from every start. Conversely, let $s < \zeta(y)$. If $f(s, y) < 0$, the level $y$ itself will do. If not, the barriers agree from $(s, y)$, which gives such a level. For the solutions: where $f(s, \cdot) < 0$ at one level, the same is true on an interval around it. So just above each level $y$, the levels blocked at a time $s < \zeta(y)$ have positive measure, and Step 4 of the [proof of Theorem 1](../2-uniqueness.md#proof) holds at $y = \xi$ too. So every non-decreasing solution is within the bounds, where solutions are unique. ∎

## In Lean

- [Conditions.lean](../../lean/TimeMonotoneODEs/Appendices/Conditions.lean): `SupEqEssSup` is (M), and `supEqEssSup_iff` its second form. Parts 1, 2 and 4 of Proposition 10 are `ZeroPathEqEssLimsup.supEqEssSup`, `uniqueness_of_supEqEssSup` and `zeroPathEqEssLimsup_iff_supEqEssSup`. `strictBarrierEqRightLim_iff_iSup` is the first part of Proposition 11, and `uniqueness_of_strictBarrier` the uniqueness after it.
- [Sharpness.lean](../../lean/TimeMonotoneODEs/Appendices/Sharpness.lean): `sharpness_of_not_supEqEssSup` is part 3 of Proposition 10.
- [Barriers.lean](../../lean/TimeMonotoneODEs/SingularLimit/Barriers.lean): `StrictBarrierEqRightLim` says that the barriers agree. [LimitSharpness.lean](../../lean/TimeMonotoneODEs/Appendices/LimitSharpness.lean): `strictBarrierEqRightLim_iff_tendsto` is the second part of Proposition 11.
- [LimitStarts.lean](../../lean/TimeMonotoneODEs/Appendices/LimitStarts.lean): `singularLimit_iff_localMax` and `singularLimit_iff_above` are the two parts of Proposition 12, with `existsUnique_monotone_of_above`, `zeroPathEqEssLimsup_and_of_above` and `StrictInTime.limsup_above`. The examples are `exists_limit_not_closure` and `exists_closure_not_strictBarrierEqRightLim`.
- [LimitExamples.lean](../../lean/TimeMonotoneODEs/Appendices/LimitExamples.lean): `exists_two_limits` is the field $(1 - x)^+ - (x - 2)^+$.
