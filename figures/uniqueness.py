"""Uniqueness and (Z): one field, four levels where the zero path behaves differently.

Field f(t, x) = 4 (G(t) - m(x)) from (tau, xi) = (0, 0); (P) holds, since f(0, x) = -4x for x < 0.
G is piecewise linear and pauses at the values 1, 2 and 4, so f(., x) = 0 on a time interval
exactly when m(x) is one of them. Then zeta(x) = sup{t : G(t) <= m(x)}. Near each level k,
m = k + p(x - k), with square-root profiles p, so f is not Lipschitz in x there:
  x = 1  m rises through 1: zeta steps; (Z) holds;
  x = 2  m oscillates about 2 just above x = 2: zeta(2) is the ess limsup of the comb above it,
         though in the pause f > 0 at levels arbitrarily close above 2 (zoom); (Z) holds;
  x = 3  m peaks at 3.3, not a pause value: zeta has a spike but is continuous; (Z) holds;
  x = 4  m peaks at 4: f(., 4) = 0 on [6, 7], but zeta < 6 at the levels near 4; (Z) fails.
The solution within the bounds: Euler steps kept at or below the barrier (by Step 2 of the
proof it is unique). The second solution follows it to the level 4 and leaves at once, by Euler
steps from 4 + 1e-12; it may leave at any time until 7. All curves are computed from f.
"""

import matplotlib.pyplot as plt
import numpy as np

from time_monotone_odes import style

T_END, X_MAX, LAM, DT = 7.8, 5.0, 4.0, 1e-4
G_KNOTS = ([0, 1, 2, 3, 4, 6, 7, 9], [0, 1, 1, 2, 2, 4, 4, 6])
ZOOM = ((2.7, 4.5), (1.995, 2.105))
LEVELS = [(1, "step"), (2, "oscillation"), (3, "spike"), (4, "cusp")]


def G(t):
    return np.interp(t, *G_KNOTS)


def m(x):
    x = np.asarray(x, float)
    u = x - np.floor(np.clip(x, 0.5, 4.4) + 0.5)
    s = np.sign(u) * np.sqrt(np.abs(u) / 2)  # s(+-1/2) = +-1/2: the windows join up
    with np.errstate(divide="ignore", invalid="ignore"):
        osc = np.where(u > 0, s * np.cos(4.53 * np.log(2 * u)), s)
    peak = 0.3 - 0.8 * np.sqrt(2 * np.abs(u)) + 2 * np.maximum(u, 0)
    cusp = np.where(u < 0, s, u**2 / 4 - s)
    k = np.floor(np.clip(x, 0.5, 4.4) + 0.5)
    p = np.select([k == 1, k == 2, k == 3], [s, osc, peak], cusp)
    return np.where(x < 0.5, x, k + p)


def f(t, x):
    return LAM * (G(t) - m(x))


def solve(ts, cap, x0=0.0, k0=0):
    """Explicit Euler for x' = f(t, x) from (ts[k0], x0), kept at or below cap."""
    xs = np.full_like(ts, np.nan)
    xs[k0] = x0
    for k in range(k0, len(ts) - 1):
        xs[k + 1] = min(xs[k] + DT * f(ts[k], xs[k]), cap[k + 1])
    return xs


def main():
    style.set_style()
    levels = np.arange(80001) / 1e4  # contains 1, 2, 3, 4 exactly; up to 8, beyond the frame
    ts = np.arange(int(T_END / DT) + 1) * DT
    gt, ml = G(ts), m(levels)
    zeta = ts[np.searchsorted(gt, ml, side="right") - 1]
    runmax = np.maximum.accumulate(ml)
    idx = np.searchsorted(runmax, gt, side="left")
    barrier = np.where(idx < len(levels), levels[np.minimum(idx, len(levels) - 1)], np.nan)

    phi = solve(ts, barrier)
    a = int(np.argmax(phi >= 4))
    psi = solve(ts, np.full_like(ts, np.inf), 4 + 1e-12, a)

    # The zero set at x = 4 is a segment that the levels next to it do not reach: draw it.
    i4 = int(np.flatnonzero(levels == 4)[0])
    needle = (max(zeta[i4 - 1], zeta[i4 + 1]), zeta[i4])

    # Plot a sparse grid, with both sides of every jump of zeta and every level in the zoom.
    keep = (np.arange(len(levels)) % 20 == 0) | ((levels >= ZOOM[1][0]) & (levels <= ZOOM[1][1]))
    jump = np.flatnonzero(np.abs(np.diff(zeta)) > 0.01)
    keep[jump] = keep[jump + 1] = True
    lv, zk, tk = levels[keep], zeta[keep], slice(None, None, 10)

    fig, ax = plt.subplots(figsize=(5.4, 4.4))
    zoom = ax.inset_axes((0.6, 0.07, 0.37, 0.3), xlim=ZOOM[0], ylim=ZOOM[1])
    eg, ink, jade = style.EGGPLANT, style.INK, style.JADE
    for axes, lw in ((ax, 1.0), (zoom, 0.8)):
        axes.fill_betweenx(lv, -1, zk, color=style.tint(eg, 0.84), lw=0, zorder=0)
        axes.plot(zk, lv, color=eg, lw=0.6 * lw, zorder=1)
        axes.plot(
            ts[tk],
            barrier[tk],
            color=ink,
            lw=0.9 * lw,
            ls=(0, (4, 2)),
            zorder=4,
            label=r"barrier $\overline{\varphi}$",
        )
        axes.plot(
            ts[tk], phi[tk], color=jade, lw=1.4 * lw, zorder=3, label="solution within the bounds"
        )
    ax.plot(needle, (4, 4), color=eg, lw=3, solid_capstyle="butt", zorder=1)
    ax.plot(
        ts[a:][tk],
        psi[a:][tk],
        color=jade,
        lw=1.4,
        ls=(0, (1, 1.2)),
        zorder=3,
        label="second solution: leaves the bounds",
    )
    ax.plot(0, 0, "o", color=ink, ms=3, zorder=5, clip_on=False)
    zoom.set(xticks=[3, 4], yticks=[2, 2.1])
    zoom.tick_params(labelsize=7, pad=2)
    ax.indicate_inset_zoom(zoom, edgecolor=ink, lw=0.5, alpha=1)

    ax.set(xlim=(0, T_END), ylim=(0, X_MAX), xlabel=r"time $t$", ylabel=r"level $x$")
    ax.set_yticks(range(5))
    for x, name in LEVELS:
        verdict = "fails" if x == 4 else "holds"
        ax.text(T_END + 0.15, x, f"{name}: (Z) {verdict}", va="center", fontsize=8.5, color=ink)
    ax.text(0.25, 4.5, r"$f(t,x) \leq 0$", color=eg, fontsize=11)
    ax.text(2.4, 0.45, r"$f(t,x) > 0$", color=ink, fontsize=11)
    ax.annotate(r"$(\tau,\xi)$", xy=(0, 0), xytext=(0.45, 0.04), color=ink, fontsize=9)
    ax.annotate(
        r"$\zeta(4) > \mathrm{ess\,lim\,sup}_{y \to 4}\, \zeta(y)$",
        xy=(6.15, 4),
        xytext=(2.6, 4.15),
        color=eg,
        fontsize=9,
        arrowprops={"arrowstyle": "-", "color": eg, "lw": 0.6},
    )
    ax.legend(loc="upper left", bbox_to_anchor=(0.0, 0.83))
    style.save(fig, __file__)


if __name__ == "__main__":
    main()
