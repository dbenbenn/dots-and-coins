"""Exact verdict of Bundo and Nakai's verifier on point files (the second opinion is bb.cpp).

usage: DISK_VERIFIER=/path/to/disjoint_unit_disk_cover verify.py [--slack] FILE...
FILE: coordinates x y x y ..., in units of the disk radius.
--slack: how much larger the disks may get (relative) while the set stays uncoverable, from a short list of values
         (a trial that takes over 10 minutes counts as failed).
"""
import os, sys
from fractions import Fraction as F
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', 'disjoint-covers'))
from cover import check

GRID = ['0.00002', '0.00005', '0.0001', '0.00015', '0.0002', '0.0003', '0.0004', '0.0005', '0.0007', '0.001', '0.0015', '0.002']


def read(path):
    v = [F(x) for x in open(path).read().split()]
    return list(zip(v[::2], v[1::2]))


def slack(points):
    """largest e in GRID such that disks of radius 1 + e still cannot cover the points"""
    best = '0'
    for e in GRID:
        if check([(x / (1 + F(e)), y / (1 + F(e))) for x, y in points], timeout=600) != 'non_coverable':
            break
        best = e
    return best


if __name__ == '__main__':
    files = [a for a in sys.argv[1:] if a != '--slack']
    if not files:
        sys.exit(__doc__)
    for f in files:
        points = read(f)
        verdict = check(points)
        extra = f', slack at least {slack(points)}' if '--slack' in sys.argv and verdict == 'non_coverable' else ''
        print(f'{f}: {len(points)} points, {verdict}{extra}', flush=True)
