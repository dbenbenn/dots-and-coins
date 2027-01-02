"""symwd.py IN OUT: make the waves `a b m C D` of a node exactly symmetric (check `symOK` of PrWp.lean): mean over the group of order 12, rounded.
(a, b) -> ((a - b)/2, (3a + b)/2) with the same C, D; (a, b) -> (-a, b) with C, -D; frequency 0: only m = 0 mod 6, D = 0. The order of the entries is kept; entries may become 0.
Prints the largest change, the sum of all changes (bound of |TP - TP'|, real units) and the largest change of a sum of C over a shell and a mode."""
import sys, numpy as np
A = np.loadtxt(sys.argv[1], dtype=np.int64); a, b, m, C, D = A.T
assert ((a + b) % 2 == 0).all()
T = np.zeros((2, 401, 401, 128), np.int64); have = np.zeros((401, 401, 128), bool)
have[a + 200, b + 200, m] = True; T[0, a + 200, b + 200, m] = C; T[1, a + 200, b + 200, m] = D
assert have.sum() == len(A), 'an entry appears twice'
c, d, p, q = np.zeros_like(C), np.zeros_like(D), a, b
for _ in range(6):
    for s in (1, -1):
        assert have[s * p + 200, q + 200, m].all(), 'the set of entries is not symmetric'
        c += T[0, s * p + 200, q + 200, m]; d += s * T[1, s * p + 200, q + 200, m]
    p, q = (p - q) // 2, (3 * p + q) // 2
rnd = lambda x: np.sign(x) * ((2 * abs(x) + 12) // 24)
C1, D1 = rnd(c), rnd(d); z = (a == 0) & (b == 0); C1[z & (m % 6 != 0)] = 0; D1[z] = 0
np.savetxt(sys.argv[2], np.stack((a, b, m, C1, D1), 1), fmt='%d')
_, k = np.unique((3 * a * a + b * b) * 128 + m, return_inverse=True)
print('largest change %d units of 2^-30, sum of the changes %.2e, largest change of a shell sum %d units of 2^-30' % (max(abs(C - C1).max(), abs(D - D1).max()), (abs(C - C1) + abs(D - D1)).sum() / 2**30, abs(np.bincount(k, (C - C1).astype(float))).max()))
