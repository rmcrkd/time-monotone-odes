"""The singular limit: solutions of eps x' = f(t, x) press against the barrier as eps -> 0.

Field f(t, x) = t - zeta(x) with zeta(x) = x + SIGMA W(x), W a Brownian path (fixed seed),
from (tau, xi) = (0, 0); zeta(x) = x below 0, so (P) holds. Here f(t, x) <= 0 exactly when
t <= zeta(x), so zeta is the zero path and the shaded set {f <= 0} is its hypograph. The
barrier is the first passage of zeta: phibar(t) = inf{x >= 0 : zeta(x) >= t}.
"""

import os

import matplotlib.pyplot as plt
import numpy as np

import style

SIGMA, SEED = 0.5, int(os.environ.get("SEED", 6))
X_MAX, N = 4.6, 46_001
EPSILONS = [(1.0, "1"), (1 / 3, "1/3"), (1 / 10, "1/10"), (1 / 30, "1/30"), (1 / 100, "1/100")]

LEVELS = np.linspace(0.0, X_MAX, N)
_steps = np.random.default_rng(SEED).normal(0.0, np.sqrt(LEVELS[1]), N - 1)
ZETA = LEVELS + SIGMA * np.concatenate([[0.0], np.cumsum(_steps)])
T_END = float(np.floor(np.maximum.accumulate(ZETA)[int(0.97 * N)] * 2) / 2)


def zeta(x):
    return np.where(x < 0, x, np.interp(x, LEVELS, ZETA))


def solve(eps, dt=1e-4):
    """Explicit Euler for eps x' = t - zeta(x) from (0, 0)."""
    ts = np.arange(0.0, T_END + dt, dt)
    xs = np.zeros_like(ts)
    for k in range(len(ts) - 1):
        xs[k + 1] = xs[k] + dt * (ts[k] - zeta(xs[k])) / eps
    return ts, xs


def barrier(ts):
    """phibar(t) = first level x >= 0 with zeta(x) >= t (the inverse of the running maximum)."""
    running_max = np.maximum.accumulate(ZETA)
    return LEVELS[np.minimum(np.searchsorted(running_max, ts), N - 1)]


def main():
    style.set_style()
    fig, ax = plt.subplots(figsize=(5.2, 4.2))  # as the uniqueness figure

    keep = slice(None, None, 4)
    ax.fill_betweenx(LEVELS[keep], -1, ZETA[keep], color=style.tint(style.EGGPLANT, 0.84), lw=0)
    ax.plot(ZETA[keep], LEVELS[keep], color=style.EGGPLANT, lw=0.4, zorder=1)

    tb = np.linspace(0, T_END, 6000)
    bar = barrier(tb)
    ax.plot(tb, bar, color=style.INK, lw=0.9, ls=(0, (4, 2)), zorder=4)

    sols = {}
    for (eps, name), colour in zip(EPSILONS, style.ramp(len(EPSILONS), 0.85, 0.0), strict=True):
        ts, xs = sols[eps] = solve(eps)
        ax.plot(
            ts[::20], xs[::20], color=colour, lw=1.1, zorder=2, label=rf"$\varepsilon = {name}$"
        )
    ax.plot(0, 0, "o", color=style.INK, ms=3, zorder=5, clip_on=False)

    ax.set(xlim=(0, T_END), ylim=(0, X_MAX), xlabel=r"time $t$", ylabel=r"level $x$")
    eg, ink = style.EGGPLANT, style.INK
    ax.text(0.2, 0.92 * X_MAX, r"$f(t,x) \leq 0$", color=eg, fontsize=11)
    ax.text(0.2, 0.86 * X_MAX, r"the hypograph of the zero path $\zeta$", color=eg, fontsize=8.5)
    ax.text(0.55 * T_END, 0.12 * X_MAX, r"$f(t,x) > 0$", color=ink, fontsize=11)
    k = int(0.62 * len(tb))
    ax.annotate(
        r"barrier $\overline{\varphi}$",
        xy=(tb[k], bar[k]),
        xytext=(tb[k] - 0.3 * T_END, bar[k] + 0.12 * X_MAX),
        color=ink,
        fontsize=9,
        arrowprops={"arrowstyle": "-", "color": ink, "lw": 0.6},
    )
    ax.annotate(
        r"$(\tau,\xi)$",
        xy=(0, 0),
        xytext=(0.12 * T_END, 0.01 * X_MAX),
        color=ink,
        fontsize=9,
        arrowprops={"arrowstyle": "-", "color": ink, "lw": 0.6, "shrinkA": 1, "shrinkB": 3},
    )
    ts, xs = sols[1.0]
    t0 = 0.8 * T_END
    x1, xb = float(np.interp(t0, ts, xs)), float(barrier(np.array([t0]))[0])
    ax.annotate(
        r"$\varepsilon \to 0$",
        xy=(t0, xb - 0.04 * X_MAX),
        xytext=(t0 + 0.02 * T_END, x1 + 0.35 * (xb - x1)),
        color=ink,
        fontsize=9,
        arrowprops={"arrowstyle": "->", "color": ink, "lw": 0.6},
    )
    ax.legend(loc="lower right")

    style.save(fig, __file__)


if __name__ == "__main__":
    main()
