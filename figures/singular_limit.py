"""The singular limit: solutions of eps x' = f(t, x) press against the barrier as eps -> 0.

Field f(t, x) = t - g(x) with g(x) = x + 0.6 sin(3x), from (tau, xi) = (0, 0). Here
f(t, x) <= 0 exactly when t <= g(x), so the zero path is zeta = g and the shaded set
{f <= 0} is its hypograph. The barrier is the first passage of g.
"""

import matplotlib.pyplot as plt
import numpy as np

from time_monotone_odes import style

T_END, X_MAX = 4.0, 4.6
EPSILONS = [(1.0, "1"), (1 / 3, "1/3"), (1 / 10, "1/10"), (1 / 30, "1/30"), (1 / 100, "1/100")]


def zeta(x):
    return x + 0.6 * np.sin(3 * x)


def f(t, x):
    return t - zeta(x)


def solve(eps, dt=1e-4):
    """Explicit Euler for eps x' = f(t, x); dt is far below the stability limit 2 eps / 2.8."""
    ts = np.arange(0.0, T_END + dt, dt)
    xs = np.empty_like(ts)
    xs[0] = 0.0
    for k in range(len(ts) - 1):
        xs[k + 1] = xs[k] + dt * f(ts[k], xs[k]) / eps
    return ts, xs


def barrier(ts, levels):
    """First level x >= 0 with f(t, x) <= 0, on a fine grid of levels."""
    z = zeta(levels)
    return np.array([levels[np.argmax(z >= t)] for t in ts])


def main():
    style.set_style()
    fig, ax = plt.subplots(figsize=(6.5, 4.6))

    levels = np.linspace(0, X_MAX, 4000)
    z = zeta(levels)
    ax.fill_betweenx(levels, -1, z, color=style.tint(style.EGGPLANT, 0.84), lw=0, zorder=0)
    ax.plot(z, levels, color=style.EGGPLANT, lw=0.6, zorder=1)

    tb = np.linspace(0, T_END, 4000)
    ax.plot(tb, barrier(tb, levels), color=style.INK, lw=0.9, ls=(0, (4, 2)), zorder=4)

    for (eps, name), colour in zip(EPSILONS, style.ramp(len(EPSILONS), 0.85, 0.0), strict=True):
        ts, xs = solve(eps)
        ax.plot(
            ts[::20], xs[::20], color=colour, lw=1.1, zorder=2, label=rf"$\varepsilon = {name}$"
        )
    ax.plot(0, 0, "o", color=style.INK, ms=3, zorder=5, clip_on=False)

    ax.set(xlim=(0, T_END), ylim=(0, X_MAX), xlabel=r"time $t$", ylabel=r"level $x$")

    eg, ink = style.EGGPLANT, style.INK
    ax.text(0.25, 3.95, r"$f(t,x) \leq 0$", color=eg, fontsize=11)
    ax.text(0.25, 3.72, r"the hypograph of the zero path $\zeta$", color=eg, fontsize=8.5)
    ax.text(2.0, 0.3, r"$f(t,x) > 0$", color=ink, fontsize=11)
    ax.annotate(
        r"$t = \zeta(x)$",
        xy=(float(zeta(1.45)), 1.45),
        xytext=(0.25, 2.3),
        color=eg,
        fontsize=9,
        arrowprops={"arrowstyle": "-", "color": eg, "lw": 0.6},
    )
    ax.annotate(
        r"barrier $\overline{\varphi}$",
        xy=(2.4, 2.25),
        xytext=(1.55, 2.75),
        color=ink,
        fontsize=9,
        arrowprops={"arrowstyle": "-", "color": ink, "lw": 0.6},
    )
    ax.annotate(r"$(\tau,\xi)$", xy=(0, 0), xytext=(0.08, 0.12), color=ink, fontsize=9)
    ax.annotate(
        r"$\varepsilon \to 0$",
        xy=(3.45, 3.3),
        xytext=(3.62, 2.35),
        color=ink,
        fontsize=9,
        arrowprops={"arrowstyle": "->", "color": ink, "lw": 0.6},
    )
    ax.legend(loc="lower right")

    style.save(fig, __file__)


if __name__ == "__main__":
    main()
