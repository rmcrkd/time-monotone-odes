"""The scaled derivative in the singular limit: eps phi' for the solutions of singular_limit.py.

Above, the solutions press against the barrier. Below, eps phi_eps' = f(t, phi_eps) tends to 0 where
the barrier is continuous; at a jump, it keeps a spike of the height max f(t, .) over the jump.
"""

import numpy as np

import style
from singular_limit import LEVELS, T_END, X_MAX, ZETA, barrier, solve, zeta

EPSILONS = [(1 / 5, "1/5"), (1 / 30, "1/30"), (1 / 1000, "1/1000")]
SMALLEST = 0.1  # jumps of the barrier with a lower spike are not marked
BLOCK = 400  # the lower panel shows the maximum over each block of time steps, to keep the spikes


def spikes():
    """The jump times t of the barrier, with the height max (t - zeta) over each jump."""
    running_max = np.maximum.accumulate(ZETA)
    starts = np.flatnonzero(np.diff(running_max) > 0) + 1
    ends = np.append(starts[1:], len(ZETA))
    jumps = zip(starts, ends, strict=True)
    found = [(running_max[a], (running_max[a] - ZETA[a:b]).max()) for a, b in jumps]
    return [(t, h) for t, h in found if h > SMALLEST and t < T_END]


def main():
    style.set_style()
    fig, top = style.figure()
    left, bottom, w, h = top.get_position().bounds
    top.set_position((left, bottom + 0.5 * h, w, 0.5 * h))
    low = fig.add_axes((left, bottom, w, 0.45 * h))

    keep = slice(None, None, 4)
    top.fill_betweenx(LEVELS[keep], -1, ZETA[keep], color=style.tint(style.EGGPLANT, 0.84), lw=0)
    tb = np.linspace(0, T_END, 6000)
    top.plot(tb, barrier(tb), color=style.INK, lw=0.9, ls=(0, (4, 2)), zorder=4)
    for (eps, name), colour in zip(EPSILONS, style.ramp(3, 0.85, 0.0), strict=True):
        ts, xs = solve(eps, dt=1e-5)
        top.plot(ts[::100], xs[::100], color=colour, lw=1.0, label=rf"$\varepsilon = {name}$")
        n = len(ts) // BLOCK * BLOCK
        scaled = (ts - zeta(xs))[:n].reshape(-1, BLOCK).max(axis=1)
        low.plot(ts[:n:BLOCK], scaled, color=colour, lw=0.9)
    t, height = np.array(spikes()).T
    low.plot(t, height, "o", mfc="white", mec=style.INK, mew=0.6, ms=3.2, zorder=5, clip_on=False)

    top.set(xlim=(0, T_END), ylim=(0, X_MAX), ylabel=r"level $x$", xticklabels=[])
    low.set(xlim=(0, T_END), ylim=(0, 1.6 * height.max()), xlabel=r"time $t$")
    low.set_ylabel(r"$\varepsilon\,\varphi_\varepsilon'$")
    right = 1.03 * T_END
    top.legend(loc="upper left", bbox_to_anchor=(1.02, 1.0), borderaxespad=0.0)
    top.text(right, 0.4 * X_MAX, "dashed: the barrier", fontsize=8)
    note = "circles: the maximum\nof $f(t, \\cdot)$ over a\njump of the barrier,\nif at least 0.1"
    low.text(right, 0.8 * height.max(), note, va="center", fontsize=8)
    style.save(fig, __file__)


if __name__ == "__main__":
    main()
