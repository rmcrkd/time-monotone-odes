"""The zero path: what time-monotonicity allows, what it forbids, and the barrier.

Each panel shows the set {f <= 0} = {t <= zeta(x)} (shaded) with time across and level up.
  left: a jump and a removable discontinuity. Both are allowed: zeta
    takes the largest value nearby, or more;
  middle: one level open among blocked ones. It is impossible: if f > 0 at
    one level then f > 0 near it;
  right: the running maximum of zeta over [xi, x], from the start (0, 0). Read as a function of
    time it is the barrier, which jumps where the running maximum is constant.
"""

import matplotlib.pyplot as plt
import numpy as np

import style

T_MAX = 3.0
X = np.linspace(0, 1, 4001)
EG, INK = style.EGGPLANT, style.INK


def smooth(x):
    return 1.35 + 0.35 * np.sin(5 * x)


def jump(x):
    return np.where(x <= 0.45, 1.9 - 0.8 * x, 0.7 + 0.9 * x)


def wavy(x):
    return 2.3 * x + 0.75 * np.sin(8.5 * x)


def shade(ax, zeta):
    ax.fill_betweenx(X, -1, zeta, color=style.tint(EG, 0.84), lw=0, zorder=0)


def curve(ax, zeta, *spans):
    for lo, hi in spans or [(0, 1)]:
        k = (X >= lo) & (X <= hi)
        ax.plot(zeta[k], X[k], color=EG, lw=0.8, zorder=1)


def dot(ax, t, x, full):
    ax.plot(t, x, "o", ms=3, mec=EG, mew=0.8, mfc=EG if full else "white", zorder=3)


def main():
    style.set_style()
    fig, (a, b, c) = plt.subplots(1, 3, figsize=(5.8, 2.25), sharex=True, sharey=True)
    plt.rcParams["savefig.bbox"] = "standard"
    fig.subplots_adjust(left=0.08, right=0.98, bottom=0.19, top=0.89, wspace=0.08)

    z = jump(X)
    shade(a, z)
    curve(a, z, (0, 0.45), (0.4501, 1))
    dot(a, jump(0.45), 0.45, True)
    dot(a, 0.7 + 0.9 * 0.45, 0.45, False)
    a.plot((jump(0.78), 2.4), (0.78, 0.78), color=EG, lw=1.6, solid_capstyle="butt", zorder=2)
    dot(a, 2.4, 0.78, True)
    a.text(1.7, 0.45, "a jump", va="center", fontsize=8)
    a.text(2.25, 0.81, "a removable\ndiscontinuity", va="bottom", ha="center", fontsize=8)
    a.set_title("allowed")

    z = smooth(X)
    shade(b, z)
    curve(b, z)
    b.plot((0.7, smooth(0.55)), (0.55, 0.55), color="white", lw=1.6, zorder=2)
    dot(b, smooth(0.55), 0.55, False)
    dot(b, 0.7, 0.55, True)
    b.text(1.65, 0.55, "one open level", va="center", fontsize=8)
    b.set_title("impossible")

    z = wavy(X)
    top = np.maximum.accumulate(np.maximum(z, 0))
    shade(c, z)
    curve(c, z)
    c.plot(top, X, color=INK, lw=0.9, ls=(0, (4, 2)), zorder=2)
    c.plot(0, 0, "o", color=INK, ms=3, zorder=4, clip_on=False)
    c.text(1.45, 0.3, r"barrier $\overline{\varphi}$", va="center", fontsize=8)
    c.text(0.28, 0.72, r"$f \leq 0$", color=EG, fontsize=8.5)
    c.text(2.2, 0.1, r"$f > 0$", fontsize=8.5)
    c.set_title("the running maximum")

    for ax in (a, b, c):
        ax.set(xlim=(0, T_MAX), ylim=(0, 1), xticks=[0, 1, 2, 3], yticks=[0, 0.5, 1])
        ax.set_xlabel(r"time $t$")
        ax.tick_params(labelsize=7, pad=2)
        ax.title.set_fontsize(8.5)
    a.set_ylabel(r"level $x$")
    style.save(fig, __file__)


if __name__ == "__main__":
    main()
