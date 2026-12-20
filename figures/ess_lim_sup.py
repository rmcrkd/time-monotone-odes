"""(Z) in pictures: six zero paths, and the two solutions at a hair.

Each panel shows the set {f <= 0} = {t <= zeta(x)} (shaded) with time across and level up.
(Z) fails at a level exactly where this set has a hair: a segment that sticks out to the right
and that no set of levels of positive measure next to it follows.
  top row, (Z) holds: a continuous zero path; a jump; teeth of positive width that accumulate
    at a level;
  bottom row, (Z) fails: one hair; hairs that accumulate at a level (there too it fails);
    the two solutions at a hair, for f(t, x) = |x - 1/2|^(1/2) + (t - T)^+, whose set {f <= 0}
    is the hair {x = 1/2, t <= T} alone. From (0, 0) the solution reaches 1/2 at t = sqrt 2;
    it may cross at once, or wait on the hair until T. Both are computed by Euler steps.
"""

import matplotlib.pyplot as plt
import numpy as np

import style

T_MAX, T_HAIR, DT = 3.0, 2.2, 1e-4
X = np.linspace(0, 1, 4001)
ACC = 0.3  # the level at which the teeth and the hairs accumulate
TEETH = [ACC + 0.6 * 0.5**n for n in range(6)]


def base(x):
    return 0.9 + 0.35 * np.sin(5 * x) + 0.25 * x


def continuous(x):
    return 1.2 + 0.5 * np.sin(6 * x) - 0.7 * np.abs(x - 0.6) ** 0.5


def jump(x):
    return np.where(x < 0.5, 0.8 + 0.5 * x, 2.0 + 0.4 * (x - 0.5))


def thick_teeth(x):
    z = base(x)
    for a in TEETH:
        z = np.where((x >= a) & (x <= a + 0.45 * (a - ACC)), 2.3, z)
    return z


def euler(t0, x0, ts):
    """Euler steps for x' = |x - 1/2|^(1/2) + (t - T)^+ from (t0, x0), over the times ts."""
    xs = [x0]
    for t in ts[:-1]:
        x = xs[-1]
        xs.append(x + DT * (abs(x - 0.5) ** 0.5 + max(t - T_HAIR, 0.0)))
    return np.array(xs)


def shade(ax, zeta):
    eg = style.EGGPLANT
    ax.fill_betweenx(X, -1, zeta, color=style.tint(eg, 0.84), lw=0, zorder=0)
    ax.plot(zeta, X, color=eg, lw=0.6, zorder=1)


def hair(ax, x, t0, t1):
    ax.plot((t0, t1), (x, x), color=style.EGGPLANT, lw=1.6, solid_capstyle="butt", zorder=2)


def main():
    style.set_style()
    fig, axs = plt.subplots(2, 3, figsize=style.FIGSIZE, sharex=True, sharey=True)
    plt.rcParams["savefig.bbox"] = "standard"
    fig.subplots_adjust(left=0.08, right=0.98, bottom=0.12, top=0.92, wspace=0.08, hspace=0.32)
    (a, b, c), (d, e, g) = axs

    shade(a, continuous(X))
    a.set_title("continuous: holds")
    shade(b, jump(X))
    b.set_title("a jump: holds")
    shade(c, thick_teeth(X))
    c.plot(2.3, ACC, "o", color=style.EGGPLANT, ms=2, zorder=3)
    c.set_title("thick teeth: holds")

    shade(d, base(X))
    hair(d, 0.55, base(0.55), 2.4)
    d.set_title("a hair: fails")
    shade(e, base(X))
    for x in [*TEETH, ACC]:
        hair(e, x, base(x), 2.3)
    e.set_title("hairs: fails")

    hair(g, 0.5, 0, T_HAIR)
    t_hit = 2**0.5
    ts = np.arange(0, T_MAX + DT, DT)
    early = ts <= t_hit
    g.plot(ts[early], 0.5 - (0.5**0.5 - ts[early] / 2) ** 2, color=style.JADE, lw=1.4, zorder=3)
    late = ts[~early]
    g.plot(late, euler(t_hit, 0.5 + 1e-12, late), color=style.JADE, lw=1.4, zorder=3)
    wait = ts[ts >= T_HAIR]
    g.plot((t_hit, T_HAIR), (0.5, 0.5), color=style.JADE, lw=1.4, ls=(0, (1, 1.2)), zorder=3)
    g.plot(wait, euler(T_HAIR, 0.5 + 1e-12, wait), color=style.JADE, lw=1.4, ls=(0, (1, 1.2)))
    g.text(1.75, 0.82, "crosses", color=style.JADE, fontsize=8)
    g.text(2.3, 0.3, "waits", color=style.JADE, fontsize=8)
    g.set_title("at a hair: two solutions")

    for ax in axs.flat:
        ax.set(xlim=(0, T_MAX), ylim=(0, 1), xticks=[0, 1, 2, 3], yticks=[0, 0.5, 1])
        ax.tick_params(labelsize=7, pad=2)
        ax.title.set_fontsize(8.5)
    for ax in axs[1]:
        ax.set_xlabel(r"time $t$")
    for ax in axs[:, 0]:
        ax.set_ylabel(r"level $x$")
    style.save(fig, __file__)


if __name__ == "__main__":
    main()
