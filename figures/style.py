"""Figure style: palette, fonts and output.

Palette. Three source colours; the rest is derived in CIELAB:
  * line colours: the same hues at lightness L* = 50, so they carry equal weight;
  * the sequential ramp runs eggplant (L* 26) -> jade (L* 61) -> silver (L* 80);
  * ink, for text and emphasis: a dark navy.

Fonts. With LuaLaTeX and the EB Garamond and Garamond-Math fonts installed (TeX Live has
both), text and mathematics are typeset by LuaLaTeX. Without them, matplotlib's own fonts
are used, so the figures build with `uv` alone. The committed figures use the full set-up.

Output. `save` writes <name>.pdf and <name>.svg next to the figure script, or into the
directory named by the environment variable FIGURES_OUT (used by the checks).
"""

import os
import shutil
import subprocess
from pathlib import Path

import matplotlib as mpl
import matplotlib.pyplot as plt
import numpy as np
from cycler import cycler
from matplotlib.colors import ListedColormap

SOURCE = {"eggplant": "#4F2683", "jade": "#00A3AB", "silver": "#C1C6C8"}
JADE, EGGPLANT, SILVER = "#01848B", "#9061C4", "#73787A"  # L* = 50, hues preserved
INK = "#2F2C3D"  # L* = 19
COLOURS = [JADE, EGGPLANT, SILVER]

TEX_PREAMBLE = r"""
\usepackage{amsmath}
\usepackage{fontspec}
\usepackage{unicode-math}
\setmainfont{EBGaramond-Regular.otf}[ItalicFont=EBGaramond-Italic.otf,
  BoldFont=EBGaramond-Bold.otf, BoldItalicFont=EBGaramond-BoldItalic.otf, Numbers=Lining]
\setmathfont{Garamond-Math.otf}[StylisticSet={7,9}]
"""

# sRGB (D65) <-> CIE XYZ
_M = np.array(
    [
        [0.4124564, 0.3575761, 0.1804375],
        [0.2126729, 0.7151522, 0.0721750],
        [0.0193339, 0.1191920, 0.9503041],
    ]
)
_WHITE = np.array([0.95047, 1.0, 1.08883])
_D = 6 / 29


def _hex_to_rgb(hexcol: str) -> np.ndarray:
    return np.array([int(hexcol[i : i + 2], 16) for i in (1, 3, 5)]) / 255


def _srgb_to_lab(hexcol: str) -> np.ndarray:
    c = _hex_to_rgb(hexcol)
    c = np.where(c <= 0.04045, c / 12.92, ((c + 0.055) / 1.055) ** 2.4)
    xyz = _M @ c / _WHITE
    f = np.where(xyz > _D**3, np.cbrt(xyz), xyz / (3 * _D**2) + 4 / 29)
    return np.array([116 * f[1] - 16, 500 * (f[0] - f[1]), 200 * (f[1] - f[2])])


def _lab_to_srgb(lab: np.ndarray) -> np.ndarray:
    fy = (lab[0] + 16) / 116
    f = np.array([fy + lab[1] / 500, fy, fy - lab[2] / 200])
    xyz = np.where(f > _D, f**3, 3 * _D**2 * (f - 4 / 29)) * _WHITE
    c = np.linalg.solve(_M, xyz)
    c = np.where(c <= 0.0031308, 12.92 * c, 1.055 * np.abs(c) ** (1 / 2.4) - 0.055)
    return np.clip(c, 0, 1)


def tint(hexcol: str, t: float) -> tuple[float, float, float]:
    """Blend towards white by the fraction t (0: the colour, 1: white)."""
    c = _hex_to_rgb(hexcol)
    r, g, b = c + (1 - c) * t
    return float(r), float(g), float(b)


def _lab_colormap(name: str, stops: list[str], n: int = 256) -> ListedColormap:
    labs = [_srgb_to_lab(h) for h in stops]
    cols = []
    for x in np.linspace(0, 1, n) * (len(labs) - 1):
        i = min(int(x), len(labs) - 2)
        w = x - i
        cols.append(_lab_to_srgb((1 - w) * labs[i] + w * labs[i + 1]))
    return ListedColormap(cols, name=name)


RAMP = _lab_colormap("tmo_ramp", [SOURCE["eggplant"], SOURCE["jade"], SOURCE["silver"]])


def ramp(n: int, lo: float = 0.0, hi: float = 0.85) -> list:
    """n colours along the ramp, from dark (eggplant) towards light (silver)."""
    return [RAMP(lo + (hi - lo) * i / max(n - 1, 1)) for i in range(n)]


def tex_available() -> bool:
    """True when LuaLaTeX can typeset the figures in EB Garamond and Garamond-Math.

    FIGURES_TEX=0 turns it off: LuaLaTeX takes minutes on long paths, and the checks need no fonts.
    """
    if os.environ.get("FIGURES_TEX") == "0":
        return False
    if not (shutil.which("lualatex") and shutil.which("kpsewhich")):
        return False
    found = subprocess.run(
        ["kpsewhich", "EBGaramond-Regular.otf", "Garamond-Math.otf"],
        capture_output=True,
        text=True,
        check=False,
    )
    return len(found.stdout.split()) == 2


USE_TEX = tex_available()


def set_style() -> None:
    """Apply the figure style."""
    mpl.rcParams.update(
        {
            "axes.prop_cycle": cycler(color=COLOURS),
            "axes.edgecolor": INK,
            "axes.labelcolor": INK,
            "axes.labelsize": 9,
            "axes.titlesize": 9,
            "font.size": 9,
            "legend.fontsize": 8,
            "legend.frameon": False,
            "lines.linewidth": 0.8,
            "text.color": INK,
            "xtick.color": INK,
            "ytick.color": INK,
            "xtick.direction": "in",
            "ytick.direction": "in",
            "xtick.labelsize": 8,
            "ytick.labelsize": 8,
            "xtick.top": True,
            "ytick.right": True,
            "savefig.bbox": "tight",
            "svg.hashsalt": "time-monotone-odes",
        }
    )
    if USE_TEX:
        mpl.rcParams.update(
            {
                "font.family": "serif",
                "pgf.texsystem": "lualatex",
                "pgf.rcfonts": False,
                "pgf.preamble": TEX_PREAMBLE,
            }
        )
    else:
        mpl.rcParams.update({"font.family": "serif", "mathtext.fontset": "cm"})


# One layout for every figure, so that they show at the same size: the axes, then a right
# margin for labels or a legend. Sizes in inches.
FIGSIZE = (5.8, 3.8)
AXES = (0.45, 0.42, 4.0, 3.3)  # left, bottom, width, height


def figure() -> tuple[plt.Figure, plt.Axes]:
    """A figure and axes in the shared layout, saved at exactly FIGSIZE (not trimmed)."""
    plt.rcParams["savefig.bbox"] = "standard"
    fig = plt.figure(figsize=FIGSIZE)
    (w, h), (left, bottom, aw, ah) = FIGSIZE, AXES
    return fig, fig.add_axes((left / w, bottom / h, aw / w, ah / h))


def save(fig: plt.Figure, script: str) -> Path:
    """Write <name>.pdf and <name>.svg, where <name> is the stem of the figure script."""
    out_dir = Path(os.environ.get("FIGURES_OUT", Path(script).parent))
    out_dir.mkdir(parents=True, exist_ok=True)
    stem = Path(script).stem
    pdf, svg = out_dir / f"{stem}.pdf", out_dir / f"{stem}.svg"
    if USE_TEX:
        fig.savefig(pdf, backend="pgf", metadata={"CreationDate": None})
        if shutil.which("pdftocairo"):
            subprocess.run(["pdftocairo", "-svg", str(pdf), str(svg)], check=True)
            return svg
    else:
        fig.savefig(pdf, metadata={"CreationDate": None})
    fig.savefig(svg, metadata={"Date": None})
    return svg
