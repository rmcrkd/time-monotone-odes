"""The arrival test of maths/e-arrival-test.md, on three zero paths.

Field f(t, x) = a (t - zeta(x)); the point is (0, 0), on the zero path. Left and middle: the zero
path is a parabola, -x = c t^2, with c below and above the critical a / 8; the solutions are Euler
steps. Right: a zero path from a Brownian path; a solution between the lower polygon of
Proposition 5, which arrives at the point, and the upper one, with their corners.
"""

import matplotlib.pyplot as plt
import numpy as np

import style

A = 1.0
FLAT, STEEP = 0.8, 3.0  # c as a multiple of a / 8
ABOVE, LATE = 0.18, 1.6
ALPHA, Q, R0, DX, SEED = 0.2, 2.0, 1.0, 2e-6, 21  # right: a / sigma^2, ratio, first value of f


def parabola(share):
    c = share * A / 8
    return lambda x: np.sign(x) * np.sqrt(np.abs(x) / c)


def solution(zeta, t, x, top, dt=1e-3):
    """Euler steps from (t, x) up to the level top."""
    out = [(t, x)]
    while x < top and t < LATE:
        x += dt * max(A * (t - zeta(x)), 0.0)
        t += dt
        out.append((t, x))
    return np.array(out).T


def lines(w, q):
    """Corners of the lines of slope r / q, on a grid of levels, until f is small.

    q > 1 gives the lower polygon of Proposition 5, and q < 1 the upper one.
    """
    sigma, i, t, r = np.sqrt(A / ALPHA), 0, 0.0, R0
    corners = [(t, i)]
    while r > 0.02:
        j = np.arange(i, len(w))
        f = r + A * q * DX * (j - i) / r + sigma * (w[j] - w[i])
        out = np.flatnonzero((f >= Q * r) | (f <= r / Q))
        if len(out) == 0:
            return None
        t, i, r = t + q * DX * out[0] / r, i + out[0], r * (Q if f[out[0]] > r else 1 / Q)
        corners.append((t, i))
    return np.array(corners)


def panel(ax, x, zeta, title):
    ax.fill_betweenx(x, -50, zeta, color=style.tint(style.EGGPLANT, 0.84), lw=0)
    ax.plot(zeta, x, color=style.EGGPLANT, lw=0.6)
    ax.plot(0, 0, "o", color=style.INK, ms=3.5, zorder=6)
    ax.set(xticks=[0], yticks=[0])
    ax.set_xticklabels([r"$\tau$"])
    ax.set_yticklabels([r"$\xi$"])
    ax.set_title(title, fontsize=8.5)
    ax.set_xlabel(r"time $t$")


def main():
    style.set_style()
    fig, axes = plt.subplots(1, 3, figsize=style.FIGSIZE)
    plt.rcParams["savefig.bbox"] = "standard"
    fig.subplots_adjust(left=0.055, right=0.985, bottom=0.12, top=0.91, wspace=0.14)

    x = np.linspace(-1, ABOVE, 800)
    for ax, share, title in (
        (axes[0], FLAT, "flat parabola: solutions arrive"),
        (axes[1], STEEP, "steep parabola: all are late"),
    ):
        zeta = parabola(share)
        panel(ax, x, zeta(x), title)
        for t0 in zeta(-1.0) + np.array([0.0, 0.35, 0.7]):
            ax.plot(*solution(zeta, t0, -1.0, ABOVE), color=style.JADE, lw=1.0)
        ax.set(xlim=(-3.7, LATE), ylim=(-1, ABOVE))

    n = int(1.5 / DX)
    w = np.concatenate([[0.0], np.cumsum(np.random.default_rng(SEED).normal(0, np.sqrt(DX), n))])
    corners, upper = lines(w, Q), lines(w, 1 / Q)
    if corners is None or upper is None:
        raise RuntimeError("the lines do not arrive: choose another seed")
    t, i = corners[:, 0], corners[:, 1].astype(int)
    climb = i[-1] * DX
    k = min(len(w), int(1.18 * i[-1]))
    levels = DX * np.arange(k) - climb
    zeta = -(R0 + np.sqrt(A / ALPHA) * w[:k]) / A - t[-1]
    bx = axes[2]
    step = max(k // 3000, 1)
    panel(bx, levels[::step], zeta[::step], "Brownian: two polygons")
    path = solution(lambda y: np.interp(y, levels, zeta), -t[-1], -climb, -1e-3 * climb, dt=1e-4)
    mark = {"lw": 0.9, "marker": "o", "ms": 1.8}
    bx.plot(upper[:, 0] - t[-1], DX * upper[:, 1] - climb, color=style.SILVER, **mark)
    bx.plot(*path[:, ::10], color=style.JADE, lw=1.0)
    bx.plot(t - t[-1], DX * i - climb, color=style.INK, **mark)
    bx.set(xlim=(-1.5 * t[-1], 0.35 * t[-1]), ylim=(-climb, 0.18 * climb))

    axes[0].text(0.05, 0.9, r"$f \leq 0$", transform=axes[0].transAxes, color=style.EGGPLANT)
    axes[0].set_ylabel(r"level $x$", labelpad=-2)
    style.save(fig, __file__)


if __name__ == "__main__":
    main()
