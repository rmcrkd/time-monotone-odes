"""Where (C) fails, the limit depends on the family of fields.

The field f(x) = (1 - x)^+ - (x - 2)^+ is zero on [1, 2] and negative above 2, at all times.
So from the start (0, 0) its barrier is 1 and its strict barrier is 2. Solutions of
eps x' = f_eps(x), by Euler steps:
  left: f_eps = f. They never pass the level 1, and tend to it;
  right: f_eps = f + sqrt(eps). They rise from 1 to 2 at the speed 1 / sqrt(eps), and tend to 2.
"""

import matplotlib.pyplot as plt
import numpy as np

import style

T_END, X_MAX, DT = 1.0, 2.5, 1e-5
EPSILONS = [(1 / 10, "1/10"), (1 / 30, "1/30"), (1 / 100, "1/100"), (1 / 1000, "1/1000")]
EG, INK = style.EGGPLANT, style.INK


def solve(eps, push):
    """Euler steps for eps x' = (1 - x)^+ - (x - 2)^+ + push from (0, 0)."""
    ts = np.arange(0.0, T_END + DT, DT)
    xs = np.zeros_like(ts)
    for k in range(len(ts) - 1):
        xs[k + 1] = xs[k] + DT * (max(1 - xs[k], 0) - max(xs[k] - 2, 0) + push) / eps
    return ts, xs


def main():
    style.set_style()
    fig, axs = plt.subplots(1, 2, figsize=(5.8, 2.7), sharex=True, sharey=True)
    plt.rcParams["savefig.bbox"] = "standard"
    fig.subplots_adjust(left=0.08, right=0.98, bottom=0.16, top=0.9, wspace=0.08)

    for ax, moving in zip(axs, (False, True), strict=True):
        ax.axhspan(2, X_MAX, color=style.tint(EG, 0.84), lw=0, zorder=0)
        ax.axhspan(1, 2, color=style.tint(EG, 0.93), lw=0, zorder=0)
        ax.axhline(1, color=INK, lw=0.9, ls=(0, (4, 2)), zorder=4)
        ax.axhline(2, color=INK, lw=0.9, ls=(0, (1, 1.5)), zorder=4)
        for (eps, name), colour in zip(EPSILONS, style.ramp(len(EPSILONS), 0.85, 0.0), strict=True):
            ts, xs = solve(eps, np.sqrt(eps) if moving else 0.0)
            ax.plot(ts[::100], xs[::100], color=colour, lw=1.1, label=rf"$\varepsilon = {name}$")
        ax.plot(0, 0, "o", color=INK, ms=3, zorder=5, clip_on=False)
        ax.set(xlim=(0, T_END), ylim=(0, X_MAX), xticks=[0, 0.5, 1], yticks=[0, 1, 2])
        ax.set_xticklabels(["0", "0.5", "1"])
        ax.set_xlabel(r"time $t$")
        ax.tick_params(labelsize=7, pad=2)

    left, right = axs
    left.set_title(r"$f_\varepsilon = f$", fontsize=8.5)
    right.set_title(r"$f_\varepsilon = f + \sqrt{\varepsilon}$", fontsize=8.5)
    left.set_ylabel(r"level $x$")
    left.text(0.97, 2.25, r"$f < 0$", color=EG, fontsize=8.5, ha="right", va="center")
    left.text(
        0.97, 1.9, r"strict barrier $\overline{\varphi}^\ast$", fontsize=8, ha="right", va="top"
    )
    left.text(0.97, 1.5, r"$f = 0$", color=EG, fontsize=8.5, ha="right", va="center")
    left.text(0.97, 1.1, r"barrier $\overline{\varphi}$", fontsize=8, ha="right")
    right.legend(loc="lower right")
    style.save(fig, __file__)


if __name__ == "__main__":
    main()
