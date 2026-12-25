"""Run the Bundo–Nakai disjoint-unit-disk verifier on point sets; small driver for the 42-point search.

check(points) -> 'coverable' | 'non_coverable' | 'inconclusive'; points are (x, y) floats or
Fractions, scaled to integers by SCALE (the paper's r = 10^8).
"""
import os, subprocess, tempfile, tomllib
from concurrent.futures import ThreadPoolExecutor
from fractions import Fraction

BIN = os.environ.get('DISK_VERIFIER', 'disjoint_unit_disk_cover')      # Bundo-Nakai's verifier (supplement, doi:10.5281/zenodo.24749021), built by you
SCALE = 10**8


def write_points(points, path, scale=SCALE):
    with open(path, "w") as f:
        f.write(f"scale = {scale}\n")
        for x, y in points:
            f.write(f"\n[[points]]\nx = {round(Fraction(x) * scale)}\ny = {round(Fraction(y) * scale)}\n")


def check(points, timeout=3600, keep=None, all_covers=False, full=False):
    with tempfile.TemporaryDirectory() as d:
        pp, rp = os.path.join(d, "p.toml"), os.path.join(d, "r.toml")
        write_points(points, pp)
        try:
            subprocess.run([BIN, "--points-path", pp, "--center-discharge", "--report-path", rp] + (["--all-covers"] if all_covers else []),
                           stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL, timeout=timeout)
        except subprocess.TimeoutExpired:
            return "timeout"
        with open(rp, "rb") as f:
            rep = tomllib.load(f)
        if keep:
            import shutil; shutil.copy(rp, keep)
        return rep if full else rep["status"]


def check_many(sets, workers=8, **kw):
    with ThreadPoolExecutor(workers) as ex:
        return list(ex.map(lambda s: check(s, **kw), sets))


def p43(a=Fraction(1, 4), cols=9):
    """The paper's configuration: 3 rows x `cols` columns at spacing a, plus a point at distance a
    outward from the midpoint of each adjacent pair in the top and bottom rows."""
    xs = [a * (j - Fraction(cols - 1, 2)) for j in range(cols)]
    grid = [(x, a * i) for i in (-1, 0, 1) for x in xs]
    mids = [((xs[j] + xs[j + 1]) / 2, s * 2 * a) for s in (-1, 1) for j in range(cols - 1)]
    return grid + mids
