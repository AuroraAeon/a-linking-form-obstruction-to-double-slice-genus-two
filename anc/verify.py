#!/usr/bin/env python3
"""Reproduce the minor calculations and check two band sequences."""
import argparse
import csv
import hashlib
import json
from itertools import combinations
from math import gcd, isqrt
from pathlib import Path

CSV_SHA256 = "cd580442a521e35971680dfc233992ec88e44bc173de17b8eb1bcea22a65366a"


def require(ok, context):
    if not ok:
        raise ValueError(context)


def det(matrix):
    """Bareiss elimination with row pivoting. The empty determinant is 1."""
    if not matrix:
        return 1
    a = [row[:] for row in matrix]
    n = len(a)
    sign, last = 1, 1
    for k in range(n - 1):
        pivot = next((i for i in range(k, n) if a[i][k]), None)
        if pivot is None:
            return 0
        if pivot != k:
            a[pivot], a[k] = a[k], a[pivot]
            sign = -sign
        for i in range(k + 1, n):
            for j in range(k + 1, n):
                num = a[i][j] * a[k][k] - a[i][k] * a[k][j]
                a[i][j], remainder = divmod(num, last)
                require(remainder == 0, "inexact determinant division")
        last = a[k][k]
    return sign * a[-1][-1]


def minor(a, rows, cols):
    return det([[x for j, x in enumerate(row) if j not in cols]
                for i, row in enumerate(a) if i not in rows])


def adjugate(a):
    r = range(len(a))
    return [[(-1)**(i+j) * minor(a, {j}, {i}) for j in r] for i in r]


def cube_primes(d):
    """Odd primes whose cubes divide the odd positive integer d."""
    p = 3
    while p**3 <= d:
        if d % (p**3) == 0:
            yield p
        while d % p == 0:
            d //= p
        p += 2


def certificate(a):
    """First witness (D, c, p, i, j, C, eta*C), in increasing p, i, j."""
    require(a == [list(col) for col in zip(*a)], "matrix symmetry")
    D = det(a)
    d = abs(D)
    if d % 2 == 0 or isqrt(d)**2 == d or len(a) < 2:
        return None
    eta = 1 if D % 4 == 3 else -1
    primes = list(cube_primes(d))
    if not primes:
        return None
    c = gcd(*(x for row in adjugate(a) for x in row))
    for p in primes:
        if c % p or c % (p*p) == 0:
            continue
        for i, j in combinations(range(len(a)), 2):
            C = minor(a, {i, j}, {i, j})
            if pow(eta*C, (p-1)//2, p) == p-1:
                return D, c, p, i+1, j+1, C, eta*C
            if C % p:
                break  # The nonzero principal minors of this size agree up to squares mod p.
    return None


def comparison(a):
    """Use columns 3 and 4 of 7 A^{-1}, reduced modulo the integers."""
    D, adj = det(a), adjugate(a)
    require(D == -63, "10_74 determinant")
    for j in (2, 3):
        col = [7*row[j] for row in adj]
        require(any(t % D for t in col) and all(3*t % D == 0 for t in col),
                "10_74 order")
        require(49*adj[j][j] % D == 0, "10_74 self-pairing")
    require((49*adj[2][3] - D//3) % D == 0, "10_74 mutual pairing")
    require(certificate(a) is None, "10_74 comparison")
    print("10_74   two isotropic lines, mutual pairing 1/3 for +A^{-1}")


def rotate(w):
    return min((w[i:]+w[:i] for i in range(len(w))), default=[])


def sign(a):
    return 1 if a > 0 else -1


def replay(name, braid, trace):
    w = rotate(braid["word"])
    n = 1 + max(map(abs, w))
    saddles = 0
    if trace:
        print(name, "start", n, w)
    for token in braid["moves"].split():
        op = token[0]
        args = list(map(int, token[1:].split(",")))
        require(len(args) == (2 if op == "I" else 1), token)
        k = args[0]
        if op == "H":
            require(k == 0, token)
            w = [sign(x)*(n-abs(x)) for x in w]
        elif op == "D":
            require(k == n-1 and list(map(abs, w)).count(k) == 1, token)
            w = [x for x in w if abs(x) != k]
            n -= 1
        else:
            require(1 <= k <= len(w), token)
            w = w[k-1:] + w[:k-1]
            if op == "F":
                require(len(w) >= 2 and abs(abs(w[0])-abs(w[1])) >= 2, token)
                w[:2] = w[1], w[0]
            elif op == "R":
                a, b, c = w[:3]
                require(abs(a) == abs(c) and abs(abs(a)-abs(b)) == 1, token)
                require(a*c < 0 or a*b > 0, token)
                w[:3] = [sign(c)*abs(b), sign(b)*abs(a), sign(a)*abs(b)]
            elif op == "C":
                require(len(w) >= 2 and w[0] == -w[1], token)
                w = w[2:]
            elif op == "S":
                w = w[1:]
                saddles += 1
            elif op == "I":
                require(0 < abs(args[1]) < n, token)
                w.insert(0, args[1])
                saddles += 1
            else:
                raise ValueError(token)
        w = rotate(w)
        require(all(0 < abs(x) < n for x in w), token)
        if trace:
            print(name, token, n, w)
    require(n == 2 and not w and saddles == 3, name)
    print(name, "  3 oriented saddles, empty word on 2 strands")


def scan(path, data):
    require(hashlib.sha256(path.read_bytes()).hexdigest() == CSV_SHA256,
            "expected knotinfo_data_complete.csv from database-knotinfo 2026.12.16")
    hits, intervals, total = {}, [], 0
    expected = {**data["table"], **data["comparison"]}
    seen = set()
    with path.open(encoding="utf-8-sig", newline="") as f:
        for row in csv.DictReader(f, delimiter="|"):
            crossing = row["crossing_number"]
            if not crossing.isdigit() or not 0 < int(crossing) <= 12:
                continue
            total += 1
            k, g = row["name"], row["double_slice_genus"]
            if k not in expected and not g.startswith("["):
                continue
            v = json.loads(row["seifert_matrix"])
            a = [[x+y for x, y in zip(r, t)] for r, t in zip(v, zip(*v))]
            if k in expected:
                require(a == expected[k], k)
                seen.add(k)
            if k in data["braids"]:
                require(json.loads(row["braid_notation"]) == data["braids"][k]["word"], k)
            if g.startswith("["):
                intervals.append((k, int(crossing)))
                if certificate(a):
                    require(g == "[2,3]", k)
                    hits[k] = a
    require(total == 2977 and len(intervals) == 55, "census")
    require([k for k, n in intervals if n <= 9] == ["9_48"], "through nine crossings")
    require(seen == set(expected) and hits == data["table"], "scan results")
    print("KnotInfo   2977 rows, 55 intervals, 12 matches, 43 other intervals")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--csv", type=Path, metavar="FILE",
                        help="scan knotinfo_data_complete.csv from release 2026.12.16")
    parser.add_argument("--trace", action="store_true", help="print each braid move")
    options = parser.parse_args()
    data = json.loads(Path(__file__).with_name("data.json").read_text(encoding="utf-8"))
    require(len(data["table"]) == 12, "table length")
    print("K            D   j     C   eta*C")
    for k, a in data["table"].items():
        result = certificate(a)
        require(result is not None, k)
        D, c, p, i, j, C, signed = result
        require((c, p, i, signed % 3) == (3, 3, 1, 2), k)
        print(f"{k:8} {D:5} {j:3} {C:5} {signed:7}")
    comparison(data["comparison"]["10_74"])
    for k, braid in data["braids"].items():
        replay(k, braid, options.trace)
    if options.csv:
        scan(options.csv, data)


if __name__ == "__main__":
    main()
