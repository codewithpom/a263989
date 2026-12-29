#!/usr/bin/env python3
"""Checks for proof.md (OEIS A263989). Exact integers, standard library only, one core, about a minute."""
from itertools import permutations
from math import prod, sqrt

F = [0, 1]
while len(F) < 400: F.append(F[-1] + F[-2])

# First 120 terms of the OEIS b-file, read by antidiagonals T(1,1); T(1,2),T(2,1); ...
OEIS = [int(x) for x in """1, 2, 1, 4, 4, 1, 8, 16, 8, 1, 16, 48, 64, 16, 1, 32, 144, 288, 256, 32, 1, 64, 432, 1296, 1728, 1024, 64, 1, 128, 1296, 6480, 11664, 10368, 4096, 128, 1, 256, 3888, 32400, 97200, 104976, 62208, 16384, 256, 1, 512, 11664, 162000, 810000, 1458000, 944784, 373248, 65536, 512, 1, 1024, 34992, 810000, 6480000, 20250000, 21870000, 8503056, 2239488, 262144, 1024, 1, 2048, 104976, 4050000, 51840000, 259200000, 506250000, 328050000, 76527504, 13436928, 1048576, 2048, 1, 4096, 314928, 20250000, 414720000, 3317760000, 10368000000, 12656250000, 4920750000, 688747536, 80621568, 4194304, 4096, 1, 8192, 944784, 101250000, 3317760000, 43130880000, 212336640000, 414720000000, 316406250000, 73811250000, 6198727824, 483729408, 16777216, 8192, 1, 16384, 2834352, 506250000, 26542080000, 560701440000, 4485611520000, 13589544960000, 16588800000000, 7910156250000, 1107168750000, 55788550416, 2902376448, 67108864, 16384, 1""".split(",")]

def P(R, C):
    """Claim: number of valid permutations of an R x C grid, by the product over chain starts (r,c)."""
    return prod(F[min(R - r, (C - c + 1) // 2) + 1]
                for r in range(R) for c in range(C) if r == 0 or c < 2)

def brute_all(R, C):
    """Straight from the definition: test every one of the (RC)! permutations."""
    cells = [(r, c) for r in range(R) for c in range(C)]
    ok = {(0, 0), (1, 2), (-1, -2)}
    return sum(all((a[0]-b[0], a[1]-b[1]) in ok for a, b in zip(p, cells)) for p in permutations(cells))

def permanent(R, C):
    """Independent count without chains: place values cell by cell, remembering the used targets."""
    states = {frozenset(): 1}
    for r in range(R):
        for c in range(C):
            new = {}
            for used, w in states.items():
                for d in (-1, 0, 1):
                    t = (r + d, c + 2*d)
                    if 0 <= t[0] < R and 0 <= t[1] < C and t not in used:
                        s = used | {t}
                        new[s] = new.get(s, 0) + w
            # targets that no later cell can reach must already be used
            dead = (r - 1, c - 2)
            states = {}
            for s, w in new.items():
                if dead[0] >= 0 and dead[1] >= 0:
                    if dead not in s: continue
                    s = s - {dead}
                states[s] = states.get(s, 0) + w
    full = sum(states.values())   # every cell got a distinct in-grid target, so it is a permutation
    return full

T = lambda n, k: P(n + 1, k + 1)

# 0. lemma: permutations of a path of L points moving each by at most 1 number F(L+1)
for L in range(0, 9):
    assert sum(all(abs(x - i) <= 1 for i, x in enumerate(p)) for p in permutations(range(L))) == F[L + 1]
print("lemma: L = 0..8 ok")

# 1. raw brute force over all permutations, every grid with at most 9 cells
g = [(R, C) for R in range(1, 10) for C in range(1, 10) if R * C <= 9]
for R, C in g: assert brute_all(R, C) == P(R, C), (R, C)
print("all-permutations brute force:", len(g), "grids ok")

# 2. independent dynamic programme
g = [(R, C) for R in range(1, 8) for C in range(1, 10) if R * C <= 42]
for R, C in g: assert permanent(R, C) == P(R, C), (R, C)
print("chain-free count:", len(g), "grids ok, largest cell count", max(R*C for R, C in g))

# 3. OEIS b-file: antidiagonal d lists T(1,d), T(2,d-1), ..., T(d,1)
mine = [T(i, d + 1 - i) for d in range(1, 16) for i in range(1, d + 1)]
assert mine == OEIS
print("OEIS b-file: first", len(OEIS), "terms ok")

# 4. the theorem, including that each starting point is best possible
for n in range(1, 61):
    for k in range(2, 161):
        assert (T(n, k) == F[n + 2] * T(n, k - 1)) == (k >= 2 * n), (n, k)
for k in range(1, 81):
    h, l = (k + 2) // 2, (k + 1) // 2          # ceil and floor of (k+1)/2
    for n in range(2, 100):
        assert (T(n, k) == F[h + 1] * F[l + 1] * T(n - 1, k)) == (n >= h - 1), (n, k)
print("rows n<=60, k<=160 and columns k<=80, n<=99: ratio holds exactly from the proved start")

# 5. the 14 empirical lines on the OEIS page
assert [F[(k+2)//2 + 1] * F[(k+1)//2 + 1] for k in range(1, 8)] == [1, 2, 4, 6, 9, 15, 25]
assert [F[n + 2] for n in range(1, 8)] == [2, 3, 5, 8, 13, 21, 34]
print("all 7 column and 7 row constants match the OEIS page")

# 6. remark: same statement for any fixed vector (p,q), p,q >= 1
def G(R, C, p, q):
    return prod(F[min(-(-(R - r)//p), -(-(C - c)//q)) + 1] for r in range(R) for c in range(C) if r < p or c < q)
def brute_v(R, C, p, q):
    cells = [(r, c) for r in range(R) for c in range(C)]
    ok = {(0, 0), (p, q), (-p, -q)}
    return sum(all((a[0]-b[0], a[1]-b[1]) in ok for a, b in zip(x, cells)) for x in permutations(cells))
for p in range(1, 4):
    for q in range(1, 4):
        for R in range(1, 9):
            for C in range(1, 9):
                if R*C <= 8: assert brute_v(R, C, p, q) == G(R, C, p, q)
        for R in range(1, 16):
            const = prod(F[-(-(R - i)//p) + 1] for i in range(min(p, R)))
            for C in range(max(2, q*((R - 1)//p) + 1), 60):
                assert G(R, C, p, q) == const * G(R, C - 1, p, q), (R, C, p, q)
print("remark: vectors (p,q) with p,q <= 3 ok")
print("ALL CHECKS PASSED")
