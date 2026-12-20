"""Arrivals on the zero path, for one Brownian path w, with the Feller condition failing.

Field f(t, x) = a (t - zeta(x)), a = kappa theta, zeta(x) = (kappa x - sigma w(x) - v)/a: the
integrated square-root diffusion. With 2 kappa theta < sigma^2 the solution meets the zero path
again and again. Left: the set {f <= 0} (shaded) and the solution from (0, 0). Right: its speed V,
the variance, as a function of the level; it is 0 exactly where the solution meets the zero path.
Levels where V is 0 are marked in both panels, one mark per cluster (they accumulate).
w is sampled on a fine grid of levels and interpolated; the solution is computed by Euler steps
in time.
"""

import matplotlib.pyplot as plt
import numpy as np

import style

KAPPA, THETA, SIGMA, V0 = 1.0, 0.1, 0.6, 0.1
A = KAPPA * THETA
X_MAX, T_MAX, DT, DX = 0.6, 20.0, 2e-4, 2e-5
SEED = 7


def main():
    style.set_style()
    rng = np.random.default_rng(SEED)
    xs = np.arange(0, X_MAX + 0.2, DX)
    w = np.concatenate([[0.0], np.cumsum(rng.normal(0, np.sqrt(DX), len(xs) - 1))])
    zeta = (KAPPA * xs - SIGMA * w - V0) / A

    ts = np.arange(0, T_MAX, DT)
    phi = np.empty_like(ts)
    x = 0.0
    for i, t in enumerate(ts):
        phi[i] = x
        x += DT * max(A * (t - np.interp(x, xs, zeta)), 0.0)
    speed = A * (ts - np.interp(phi, xs, zeta))
    inside = phi <= X_MAX
    ts, phi, speed = ts[inside], phi[inside], np.maximum(speed[inside], 0.0)

    # arrivals: times where the speed is (numerically) zero, one mark per cluster of levels
    zero = np.flatnonzero(speed < 2e-3)
    hits = zero[np.concatenate([[True], np.diff(phi[zero]) > 4e-3])] if len(zero) else zero

    fig, (ax, bx) = plt.subplots(
        1, 2, figsize=style.FIGSIZE, sharey=True, gridspec_kw={"width_ratios": [2.4, 1]}
    )
    plt.rcParams["savefig.bbox"] = "standard"
    fig.subplots_adjust(left=0.09, right=0.97, bottom=0.12, top=0.95, wspace=0.06)
    eg, jade, ink = style.EGGPLANT, style.JADE, style.INK
    keep = (xs <= X_MAX) & (np.arange(len(xs)) % 10 == 0)  # 3000 points: finer than the print
    ax.fill_betweenx(xs[keep], -5, zeta[keep], color=style.tint(eg, 0.84), lw=0, zorder=0)
    ax.plot(zeta[keep], xs[keep], color=eg, lw=0.4, zorder=1)
    ax.plot(ts[::20], phi[::20], color=jade, lw=1.2, zorder=3)
    ax.plot(ts[hits], phi[hits], "o", color=ink, ms=1.6, zorder=4)
    ax.set(xlim=(0, ts[-1]), ylim=(0, X_MAX), xlabel=r"time $t$", ylabel=r"level $x$")
    ax.text(0.3, 0.54, r"$f(t,x) \leq 0$", color=eg, fontsize=10)
    ax.text(0.62 * ts[-1], 0.07, r"$f(t,x) > 0$", fontsize=10)

    bx.plot(speed[::20], phi[::20], color=jade, lw=0.9)
    bx.plot(np.zeros(len(hits)), phi[hits], "o", color=ink, ms=1.6, clip_on=False, zorder=4)
    bx.axvline(0, color=ink, lw=0.5)
    bx.set(xlim=(0, 1.05 * speed.max()), xlabel=r"variance $V = \varphi'$")
    style.save(fig, __file__)


if __name__ == "__main__":
    main()
