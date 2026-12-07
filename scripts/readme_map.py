#!/usr/bin/env python3
"""Draw the map of the chain shown in README.md, from the statuses in docs/PAPER_MAP.md.

    python3 scripts/readme_map.py           # write docs/images/map-light.svg and map-dark.svg
    python3 scripts/readme_map.py --check   # fail if the images are out of date (CI)

Every station and segment of the map names the PAPER_MAP row it shows, by Lean declaration
or by the start of its paper item; the script stops if a name matches no row or several.
Layout and labels live here, statuses only in PAPER_MAP. Standard library only.
"""
from __future__ import annotations

import math
import re
import sys
from html import escape
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
PAPER_MAP = ROOT / "docs" / "PAPER_MAP.md"
IMAGES = ROOT / "docs" / "images"

# ------------------------------------------------------------------ what the map shows

# Stations: key -> (row, label, detail, x, y, label side). A row is ("decl", name) or
# ("item", start of the paper item).
Y, BOT, R = 222, 376, 40
SP1, SP2 = 134, 58
X = {"eol": 190, "grid": 340, "ss2": 490, "ss": 640, "pc": 790}
STATIONS = {
    "eol": (("decl", "TfnpLean.EndOfLine.Instance"), "End-of-Line", "DGP09 §3.1", X["eol"], Y, "left"),
    "grid": (("decl", "TfnpLean.GridLines.Instance"), "Lines on a grid", "after CD06 §4", X["grid"], Y, "top"),
    "ss2": (("decl", "TfnpLean.StrongSperner.twoDimProblem"), "StrongSperner", "N = 2, M large", X["ss2"], Y,
            "top"),
    "ss": (("decl", "TfnpLean.StrongSperner.Instance"), "StrongSperner", "N large, M small", X["ss"], Y, "top"),
    "pc": (("decl", "TfnpLean.PureCircuit.Instance"), "Pure-Circuit", "DFHM24 Def. 1", X["pc"], Y, "right"),
    "ppad": (("decl", "TfnpLean.PPAD"), "PPAD", "class of End-of-Line", X["eol"], SP1, "left"),
    "tfnp": (("decl", "TfnpLean.TFNP"), "TFNP", "MP91", X["eol"], SP2, "left"),
    "gates": (("decl", "TfnpLean.PureCircuit.GateType"), "PURIFY, NOT, OR", "Cor. 2.2, first case", X["pc"], SP1,
              "right"),
    "gates2": (("decl", "TfnpLean.PureCircuit.GateType"), "other gate sets", "Cor. 2.2", X["pc"], SP2, "right"),
}
LINES = {"hard": "blue", "member": "orange", "class": "green", "gate": "purple"}
# Segments: (row, from, to, line, roundel letter, label under or beside it).
SEGMENTS = [
    (("decl", "TfnpLean.EndOfLine.reducesTo_gridLines"), "eol", "grid", "hard", "a", "CD06 §4"),
    (("item", "DFHM24 Remark 3 (p. 11), CD06: lines on a grid reduce to StrongSperner"), "grid", "ss2", "hard", "b",
     "CD06 §5, redone"),
    (("item", "DFHM24 Remark 3 (p. 11), CDT09: 2D Sperner reduces to StrongSperner"), "ss2", "ss", "hard", "c",
     "CDT09 snake"),
    (("item", "DFHM24 §3.2, Lemmas 3.2 to 3.6: StrongSperner reduces to Pure-Circuit"), "ss", "pc", "hard", "d",
     "DFHM24 §3.2"),
    (("decl", "TfnpLean.EndOfLine.complete_PPAD"), "eol", "ppad", "class", None, "complete|(given FNP)"),
    (("decl", "TfnpLean.PPAD_subset_TFNP"), "ppad", "tfnp", "class", None, "contains"),
    (("decl", "TfnpLean.PureCircuit.reducesTo_purifyNotOr"), "pc", "gates", "gate", None, None),
    (("item", "DFHM24 Cor. 2.2: NOR + PURIFY reduces to the other gate sets"), "gates", "gates2", "gate", None, None),
]
MEMBERSHIP = ("item", "DFHM24 Thm. 2.1: Pure-Circuit in PPAD")
HEADLINE = ("Pure-Circuit is PPAD-complete", "DFHM24, Theorem 2.1 · holds once the loop is closed")

# ------------------------------------------------------------------ statuses from PAPER_MAP

STAGES = ("planned", "drafted", "checked", "frozen")


def read_rows() -> list[tuple[str, list[str], str]]:
    rows = []
    for line in PAPER_MAP.read_text().splitlines():
        cells = [c.strip() for c in line.strip().strip("|").split("|")]
        if not line.startswith("|") or len(cells) != 4 or cells[0] in ("Paper item", "---"):
            continue
        rows.append((cells[0], re.findall(r"`([^`]+)`", cells[1]), cells[3]))
    return rows


def status(rows, ref: tuple[str, str]) -> tuple[str, str | None]:
    """(stage, proof) of the one row `ref` names; proof is 'proved', 'sorry' or None."""
    kind, name = ref
    hits = [r for r in rows if (name in r[1] if kind == "decl" else r[0].startswith(name))]
    if len(hits) != 1:
        sys.exit(f"readme_map: {name!r} matches {len(hits)} rows of docs/PAPER_MAP.md, expected one")
    text = hits[0][2]
    stage = next((s for s in ("on paper",) + STAGES if text.startswith(s)), None)
    if stage is None:
        sys.exit(f"readme_map: unknown status {text!r} for {name!r}")
    proof = "proved" if re.search(r",\s*proved", text) else "sorry" if re.search(r",\s*sorry", text) else None
    return ("planned" if stage == "on paper" else stage), proof


def seg_state(stage: str, proof: str | None) -> str:
    if proof == "proved":
        return "open" if stage in ("checked", "frozen") else "test"
    return "works" if proof == "sorry" else "planned"


# ------------------------------------------------------------------ drawing

SANS = "-apple-system, BlinkMacSystemFont, 'Segoe UI', 'Noto Sans', Helvetica, Arial, sans-serif"
# Helvetica advance widths (1/1000 em) for ' ' to '~', then '·', '§', '→', '∈': text widths
# without a font file, so the output is the same on every machine.
_W = {False: [278, 278, 355, 556, 556, 889, 667, 191, 333, 333, 389, 584, 278, 333, 278, 278, 556, 556, 556, 556,
              556, 556, 556, 556, 556, 556, 278, 278, 584, 584, 584, 556, 1015, 667, 667, 722, 722, 667, 611, 778,
              722, 278, 500, 667, 556, 833, 722, 778, 667, 778, 722, 667, 611, 722, 667, 944, 667, 667, 611, 278,
              278, 278, 469, 556, 333, 556, 556, 500, 556, 556, 278, 556, 556, 222, 222, 500, 222, 833, 556, 556,
              556, 556, 333, 500, 278, 556, 500, 722, 500, 500, 500, 334, 260, 334, 584, 278, 556, 634, 634],
      True: [278, 333, 474, 556, 556, 889, 722, 238, 333, 333, 389, 584, 278, 333, 278, 278, 556, 556, 556, 556,
             556, 556, 556, 556, 556, 556, 333, 333, 584, 584, 584, 611, 975, 722, 722, 722, 722, 667, 611, 778,
             722, 278, 556, 722, 611, 833, 722, 778, 667, 778, 722, 667, 611, 722, 667, 944, 667, 667, 611, 333,
             278, 333, 584, 556, 333, 556, 611, 556, 611, 556, 333, 611, 611, 278, 278, 556, 278, 889, 611, 611,
             611, 611, 389, 556, 333, 611, 556, 778, 556, 556, 500, 389, 280, 389, 584, 278, 556, 722, 722]}
_EXTRA = "·§→∈"


def tw(text: str, size: float, bold: bool = False, spacing: float = 0.0) -> float:
    """Approximate width in px, with room for wider system fonts."""
    units = 0
    for ch in text:
        i = ord(ch) - 32 if 32 <= ord(ch) < 127 else (95 + _EXTRA.index(ch) if ch in _EXTRA else None)
        units += _W[bold][i] if i is not None else 600
    return units * size / 1000 * 1.07 + spacing * size * max(len(text) - 1, 0)


THEMES = {
    "light": dict(bg="#ffffff", ink="#1f2328", muted="#59636e", faint="#8c959f", rule="#d1d9e0",
                  blue="#1f5fbf", orange="#d4600f", green="#1f8a4c", purple="#8250df"),
    "dark": dict(bg="#0d1117", ink="#e6edf3", muted="#9198a1", faint="#6e7681", rule="#3d444d",
                 blue="#58a6ff", orange="#f0883e", green="#3fb950", purple="#bc8cff"),
}


class Svg:
    def __init__(self, w: int, h: int, css: str):
        self.w, self.h, self.css, self.parts = w, h, css, []

    def add(self, s: str) -> None:
        self.parts.append(s)

    def text(self, x: float, y: float, s: str, cls: str, anchor: str = "start", fill: str | None = None) -> None:
        f = f' fill="{fill}"' if fill else ""
        self.add(f'<text x="{x:.1f}" y="{y:.1f}" class="{cls}" text-anchor="{anchor}"{f}>{escape(s)}</text>')

    def render(self, title: str, desc: str) -> str:
        return (f'<svg xmlns="http://www.w3.org/2000/svg" width="{self.w}" height="{self.h}" '
                f'viewBox="0 0 {self.w} {self.h}" role="img" aria-labelledby="t d">\n'
                f'<title id="t">{escape(title)}</title>\n<desc id="d">{escape(desc)}</desc>\n'
                f'<style>{self.css}</style>\n' + "\n".join(self.parts) + "\n</svg>\n")


def chevron(x: float, y: float, ang: float, color: str) -> str:
    tip_x, tip_y = x + 3 * math.cos(ang), y + 3 * math.sin(ang)
    bx, by = tip_x - 7 * math.cos(ang), tip_y - 7 * math.sin(ang)
    h = 3.5
    p1 = (bx + h * math.sin(ang), by - h * math.cos(ang))
    p2 = (bx - h * math.sin(ang), by + h * math.cos(ang))
    return (f'<path d="M{p1[0]:.1f},{p1[1]:.1f} L{tip_x:.1f},{tip_y:.1f} L{p2[0]:.1f},{p2[1]:.1f}" fill="none" '
            f'stroke="{color}" stroke-width="2" stroke-linecap="round" stroke-linejoin="round"/>')


def seg(s: Svg, d: str, color: str, state: str, c: dict) -> None:
    """open: proved, statement checked. test: proved, statement not yet checked.
    works: stated, proof open. planned: dotted."""
    if state == "planned":
        s.add(f'<path d="{d}" fill="none" stroke="{color}" stroke-width="3.2" stroke-dasharray="0.1 7.5" '
              f'stroke-linecap="round" stroke-linejoin="round"/>')
        return
    s.add(f'<path d="{d}" fill="none" stroke="{color}" stroke-width="8" stroke-linecap="round" '
          f'stroke-linejoin="round"/>')
    if state == "test":
        s.add(f'<path d="{d}" fill="none" stroke="{c["bg"]}" stroke-width="2.6" stroke-linecap="round" '
              f'stroke-linejoin="round"/>')
    elif state == "works":
        s.add(f'<path d="{d}" fill="none" stroke="{c["bg"]}" stroke-width="8" stroke-dasharray="3 7"/>')


def station(s: Svg, x: float, y: float, stage: str, color: str, c: dict, r: float = 9) -> None:
    if stage == "frozen":
        s.add(f'<circle cx="{x}" cy="{y}" r="{r + 1.5}" fill="{c["ink"]}" stroke="{c["bg"]}" stroke-width="2.5"/>'
              f'<circle cx="{x}" cy="{y}" r="{r * 0.36:.1f}" fill="{c["bg"]}"/>')
    elif stage == "checked":
        s.add(f'<circle cx="{x}" cy="{y}" r="{r}" fill="{c["bg"]}" stroke="{c["ink"]}" stroke-width="3.4"/>')
    elif stage == "drafted":
        s.add(f'<circle cx="{x}" cy="{y}" r="{r}" fill="{c["bg"]}" stroke="{color}" stroke-width="3.4"/>')
    else:
        s.add(f'<circle cx="{x}" cy="{y}" r="{r}" fill="{c["bg"]}" stroke="{c["faint"]}" stroke-width="2" '
              f'stroke-dasharray="2.4 2.4"/>')


def draw(theme: str, rows) -> str:
    c = THEMES[theme]
    W, H = 960, 500
    css = (f".nm{{font-family:{SANS};font-size:14.5px;font-weight:600;fill:{c['ink']}}}"
           f".dt{{font-family:{SANS};font-size:12px;fill:{c['muted']}}}"
           f".rl{{font-family:{SANS};font-size:11.5px;font-weight:700}}"
           f".rf{{font-family:{SANS};font-size:11px;fill:{c['muted']}}}"
           f".ti{{font-family:{SANS};font-size:18px;font-weight:700;fill:{c['ink']}}}"
           f".su{{font-family:{SANS};font-size:12.5px;fill:{c['muted']}}}"
           f".th{{font-family:{SANS};font-size:19px;font-weight:700;fill:{c['ink']}}}"
           f".pl{{font-family:{SANS};font-size:12px;font-weight:600}}"
           f".lg{{font-family:{SANS};font-size:12px;fill:{c['muted']}}}"
           f".lh{{font-family:{SANS};font-size:11px;font-weight:700;fill:{c['muted']};letter-spacing:.08em}}")
    s = Svg(W, H, css)
    st = {k: status(rows, v[0]) for k, v in STATIONS.items()}

    # title block
    s.add(f'<rect x="318" y="36" width="344" height="70" rx="8" fill="none" stroke="{c["rule"]}" '
          f'stroke-width="1.2"/>')
    s.text(490, 66, "The chain to Theorem 2.1", "ti", "middle")
    s.text(490, 88, "TfnpLean · generated from docs/PAPER_MAP.md", "su", "middle")

    # membership loop
    mstate = seg_state(*status(rows, MEMBERSHIP))
    loop = (f"M{X['pc']},{Y} V{BOT - R} Q{X['pc']},{BOT} {X['pc'] - R},{BOT} H{X['eol'] + R} "
            f"Q{X['eol']},{BOT} {X['eol']},{BOT - R} V{Y}")
    seg(s, loop, c["orange"], mstate, c)
    for x in (600, 380):
        s.add(chevron(x, BOT, math.pi, c["orange"] if mstate == "planned" else c["bg"]))

    # segments
    roundels = []
    for ref, a, b, line, letter, label in SEGMENTS:
        state = seg_state(*status(rows, ref))
        color = c[LINES[line]]
        (x0, y0), (x1, y1) = STATIONS[a][3:5], STATIONS[b][3:5]
        seg(s, f"M{x0},{y0} L{x1},{y1}", color, state, c)
        if letter:
            ang = math.atan2(y1 - y0, x1 - x0)
            s.add(chevron(x0 + (x1 - x0) * 0.78, y0 + (y1 - y0) * 0.78, ang,
                          c["bg"] if state != "planned" else color))
            roundels.append(((x0 + x1) / 2, (y0 + y1) / 2, letter, label, color))
        elif label:
            for k, part in enumerate(label.split("|")):
                s.text(x0 + 14, (y0 + y1) / 2 + 4 + 14 * (k - (label.count("|")) / 2), part, "rf")
    for x, y, letter, label, color in roundels:
        s.add(f'<circle cx="{x}" cy="{y}" r="10.5" fill="{c["bg"]}" stroke="{color}" stroke-width="2"/>')
        s.text(x, y + 4, letter, "rl", "middle", fill=color)
        s.text(x, y + 31, label, "rf", "middle")

    # membership label and the theorem inside the loop
    lab = "membership · route open"
    lw = tw(lab, 12, bold=True) + 26
    s.add(f'<rect x="{490 - lw / 2:.1f}" y="{BOT - 13}" width="{lw:.1f}" height="26" rx="13" fill="{c["bg"]}" '
          f'stroke="{c["orange"]}" stroke-width="1.8"/>')
    s.text(490, BOT + 4.5, lab, "pl", "middle", fill=c["orange"])
    s.text(490, 292, HEADLINE[0], "th", "middle")
    s.text(490, 314, HEADLINE[1], "su", "middle")

    # stations and labels
    line_of = {"ppad": "class", "tfnp": "class", "gates": "gate", "gates2": "gate"}
    for k, (_, name, detail, x, y, side) in STATIONS.items():
        stage = st[k][0]
        big = k in ("eol", "pc")
        station(s, x, y, stage, c[LINES[line_of.get(k, "hard")]], c, r=11 if big else 9)
        gap = 22 if big else 20
        if side == "top":
            s.text(x, y - 44, name, "nm", "middle")
            s.text(x, y - 27, detail, "dt", "middle")
        elif side == "left":
            s.text(x - gap, y - 1, name, "nm", "end")
            s.text(x - gap, y + 16, detail, "dt", "end")
        else:
            s.text(x + gap, y - 1, name, "nm")
            s.text(x + gap, y + 16, detail, "dt")

    # legend: two rows on one grid
    legend = [("LINES", [("open", "proved, statement checked"), ("test", "proved, statement not yet checked"),
                         ("works", "stated, proof open"), ("planned", "planned")]),
              ("STATIONS", [("frozen", "frozen"), ("checked", "checked"), ("drafted", "drafted"),
                            ("planned", "planned")])]
    head_w = max(tw(h, 11, bold=True, spacing=0.08) for h, _ in legend) + 20
    row_w = [head_w + sum(44 + tw(label, 12) + 22 for _, label in items) - 22 for _, items in legend]
    x0 = W / 2 - max(row_w) / 2
    for (head, items), y in zip(legend, (H - 62, H - 30)):
        s.text(x0 + head_w - 20, y + 4, head, "lh", "end")
        x = x0 + head_w
        for key, label in items:
            if head == "LINES":
                seg(s, f"M{x + 4},{y} H{x + 32}", c["muted"], key, c)
            else:
                station(s, x + 18, y, key, c["blue"], c, r=7)
            s.text(x + 44, y + 4, label, "lg")
            x += 44 + tw(label, 12) + 22

    words = {"open": "proved and checked", "test": "proved, statement not yet checked", "works": "stated",
             "planned": "planned"}
    hard = "; ".join(f"{g[4]} {words[seg_state(*status(rows, g[0]))]}" for g in SEGMENTS if g[4])
    return s.render("Map of the thesis: the loop from End-of-Line to Pure-Circuit and back",
                    f"Hardness line End-of-Line, lines on a grid, StrongSperner (N = 2), StrongSperner, "
                    f"Pure-Circuit; segments {hard}; membership back to End-of-Line {words[mstate]}.")


def main() -> int:
    check = "--check" in sys.argv[1:]
    rows = read_rows()
    stale = []
    for theme in THEMES:
        path = IMAGES / f"map-{theme}.svg"
        svg = draw(theme, rows)
        if check:
            if not path.exists() or path.read_text() != svg:
                stale.append(path.relative_to(ROOT))
        else:
            IMAGES.mkdir(parents=True, exist_ok=True)
            path.write_text(svg)
    if stale:
        print("readme_map: out of date, run python3 scripts/readme_map.py:", *stale)
        return 1
    print("readme_map: map " + ("up to date" if check else "written") + " (docs/images/map-*.svg)")
    return 0


if __name__ == "__main__":
    sys.exit(main())
