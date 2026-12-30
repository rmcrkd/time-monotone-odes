"""The solution space: a path that is constant for some time, and a simple field for it.

The path phi is 1 - (1 - t)^2 until t = 1, then 1 until t = 2, then 1 + (t - 2)^2. At a point (t, x)
above the path, f is the minimum of phi' from the time t until phi comes to the level x; at a point
below it, the maximum of phi' since then. This gives f = 2 max(sqrt((1 - x)^+), t - 2), drawn as a
direction field. The zero path is 2 for x >= 1 and -infinity below.
"""

import numpy as np

import style

T_END, X_MAX = 3.3, 2.45


def path(t):
    return 1 - np.maximum(1 - t, 0) ** 2 + np.maximum(t - 2, 0) ** 2


def arrival(x):
    """The time at which the path is at the level x, not 1."""
    return 1 - np.sqrt(1 - x) if x < 1 else 2 + np.sqrt(x - 1)


def f(t, x):
    return 2 * np.maximum(np.sqrt(np.maximum(1 - x, 0)), t - 2)


def main():
    style.set_style()
    fig, ax = style.figure()
    eg, ink, jade = style.EGGPLANT, style.INK, style.JADE
    ax.fill_between([0, 2], 1, X_MAX, color=style.tint(eg, 0.84), lw=0, zorder=0)
    ax.plot([2, 2], [1, X_MAX], color=eg, lw=1.2, zorder=2)

    # the direction field: short segments of one length on the page
    w, h = style.AXES[2] / T_END, style.AXES[3] / X_MAX
    for t in np.arange(0.15, T_END, 0.2):
        for x in np.arange(0.1, X_MAX, 0.175):
            v = np.array([1, f(t, x)])
            v *= 0.055 / np.hypot(v[0] * w, v[1] * h)
            ax.plot(
                [t - v[0], t + v[0]], [x - v[1], x + v[1]], color=style.SILVER, lw=0.4, zorder=1
            )

    ts = np.linspace(0, T_END, 600)
    ax.plot(ts, path(ts), color=jade, lw=1.5, zorder=3)
    ax.plot(0, 0, "o", color=ink, ms=3, zorder=5, clip_on=False)

    # a point above the path, a point below it, and the part of the path that each one reads
    for t, x in ((1.55, 1.62), (1.3, 0.4)):
        s = arrival(x)
        part = np.linspace(min(t, s), max(t, s), 200)
        ax.plot(part, path(part), color=jade, lw=4.5, alpha=0.35, solid_capstyle="butt", zorder=2)
        ax.plot([t, s], [x, x], color=ink, lw=0.7, ls=(0, (4, 2)), zorder=4)
        ax.plot([t, t], [x, path(t)], color=ink, lw=0.7, ls=(0, (1, 1.5)), zorder=4)
        ax.plot(t, x, "o", color=ink, ms=3.5, zorder=5)
        ax.plot(s, x, "o", mfc="white", mec=ink, mew=0.7, ms=3.5, zorder=5)

    ax.set(xlim=(0, T_END), ylim=(0, X_MAX), xlabel=r"time $t$", ylabel=r"level $x$")
    ax.set_xticks(range(4))
    ax.set_yticks(range(3))
    box = {"facecolor": "white", "edgecolor": "none", "pad": 1.2}
    shade = {**box, "facecolor": style.tint(eg, 0.84)}
    ax.text(0.12, 2.2, r"$f(t,x) \leq 0$", color=eg, fontsize=11, zorder=6, bbox=shade)
    ax.text(2.05, 2.25, r"zero path $\zeta$", color=eg, fontsize=9, zorder=6, bbox=box)
    right = T_END + 0.1
    above = "here, $f$ is the\nminimum of $\\varphi'$\nuntil $\\varphi$ comes\nto the level"
    below = "here, $f$ is the\nmaximum of $\\varphi'$\nsince $\\varphi$ was\nat the level"
    ax.text(right, 1.62, above, va="center", fontsize=8.5)
    ax.text(right, 0.4, below, va="center", fontsize=8.5)
    ax.text(right, 2.35, r"the path $\varphi$", color=jade, va="center", fontsize=9)
    style.save(fig, __file__)


if __name__ == "__main__":
    main()
