"""The chain at one level, in its four cases.

Each panel shows a region {f <= 0} (shaded) with time across and level up; it is darker where
f < 0. At the marked level, the dots are at the times
  a = lim sup zeta^*,  b = ess lim sup zeta,  c = zeta,
where zeta and zeta^* are the last times at which f <= 0 and f < 0, as functions of the level.
(Z) says that b = c, and (C) that a = b.
"""

import matplotlib.pyplot as plt
import numpy as np

import style

T_MAX, LEVEL = 3.0, 0.5
X = np.linspace(0, 1, 801)


def edge(x):
    """The time at which f stops being negative, for every panel."""
    return 1.1 - 0.3 * np.sin(5 * (x - LEVEL)) - 0.1 * np.sin(13 * (x - LEVEL))


def main():
    style.set_style()
    eg, ink = style.EGGPLANT, style.INK
    fig, axs = plt.subplots(1, 4, figsize=(5.8, 1.8), sharex=True, sharey=True)
    plt.rcParams["savefig.bbox"] = "standard"
    fig.subplots_adjust(left=0.06, right=0.99, bottom=0.13, top=0.87, wspace=0.08)

    cases = [("both hold", 0, 0), ("(Z) alone", 0.7, 0), ("(C) alone", 0, 0.7)]
    a = edge(np.array(LEVEL))
    for ax, (title, strip, needle) in zip(axs, [*cases, ("neither", 0.7, 0.7)], strict=True):
        ax.fill_betweenx(X, -1, edge(X), color=style.tint(eg, 0.68), lw=0, zorder=0)
        if strip:
            ax.fill_betweenx(X, edge(X), edge(X) + strip, color=style.tint(eg, 0.88), lw=0)
        ax.plot(edge(X) + strip, X, color=eg, lw=0.6)
        b = a + strip
        c = b + needle
        if needle:
            ax.plot((b, c), (LEVEL, LEVEL), color=eg, lw=1.6, solid_capstyle="butt")
        names: dict[float, str] = {}
        for time, name in ((a, "a"), (b, "b"), (c, "c")):
            names[float(time)] = f"{names[float(time)]}={name}" if float(time) in names else name
        for time, name in names.items():
            ax.plot(time, LEVEL, "o", color=ink, ms=2.6, zorder=4)
            ax.text(time + 0.06, LEVEL + 0.06, f"${name}$", color=ink, fontsize=8, zorder=4)
        ax.set_title(title, fontsize=8.5)
        ax.set(xlim=(0, T_MAX), ylim=(0, 1), xticks=[], yticks=[])
        ax.set_xlabel(r"time $t$", fontsize=8.5)
    axs[0].set_ylabel(r"level $x$", fontsize=8.5)
    axs[0].text(0.12, 0.12, r"$f < 0$", color=ink, fontsize=8)
    axs[0].text(2.0, 0.85, r"$f > 0$", color=ink, fontsize=8)
    axs[1].text(1.36, 0.07, r"$f = 0$", color=ink, fontsize=8)
    style.save(fig, __file__)


if __name__ == "__main__":
    main()
