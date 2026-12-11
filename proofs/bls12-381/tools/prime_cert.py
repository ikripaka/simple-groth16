#!/usr/bin/env python3
"""Pocklington certificates for BLS12-381's p and r, as theories/Math/Primes.v (Math/Prime.v's check_cert).

Copied from groth16-bn254/tools/prime_cert.py (commit a0290b7): BLS12-381's x, p, r.

    prime_cert.py out.v              # Math/Primes.v: p and r
    prime_cert.py --cofactor out.v   # Math/CofactorPrimes.v: q403, the 403-bit prime of #E'(F_p2) (D-B-09)

Each entry (N, a, [(q, e)]) has F = prod q^e dividing N - 1 with F^2 > N, and every q is 2 or the N of an earlier
entry.  Unlike BN254's tool, N - 1 need not be fully factored: the factoring (trial division, Pollard rho with a
time budget) stops once the primes found give F^2 > N, and a cofactor it cannot split is left out of F (D-B-02).
KNOWN lists prime factors found once by other means, tried by division first.  The factoring only finds the
certificate: Rocq checks it.
"""

from __future__ import annotations

import math
import os
import random
import subprocess
import sys
import time

X = -0xD201000000010000
R = X**4 - X**2 + 1
P = (X - 1) ** 2 * R // 3 + X
# the numbers to certify; Primes.v states a theorem for each
NUMBERS = [P, R]
# #E'(F_p2) = h2 r, h2 = 13^2 23^2 2713 11953 262069 q403 (D-B-08); CofactorPrimes.v certifies q403
Q403 = 402096035359507321594726366720466575392706800671181159425656785868777272553337714697862511267018014931937703598282857976535744623203249


def probable_prime(n: int) -> bool:
    if n < 2:
        return False
    for q in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37):
        if n % q == 0:
            return n == q
    d, s = n - 1, 0
    while d % 2 == 0:
        d, s = d // 2, s + 1
    for a in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41):
        if a % n == 0:
            continue
        x = pow(a, d, n)
        if x in (1, n - 1):
            continue
        for _ in range(s - 1):
            x = x * x % n
            if x == n - 1:
                break
        else:
            return False
    return True


# Prime factors found once by other means; division by them is tried first (D-B-02).  p - 1's 305-bit cofactor is
# their product: PARI/GP 2.19.1, `factor(C)`, 0.9 s (ECM).
KNOWN: list[int] = [
    2584487767265781317813,
    15778400344354997994418419698270088123916926905054652752758194827714659,
    # the 197-bit cofactor of the second's q - 1, the same way
    92691255082156974996979,
    1125266252156850182658904441386709967,
    # q403 - 1 (--cofactor): two factors of its 213-bit cofactor, by PARI (D-B-09)
    86246152412150184989,
    81162125843606155545104998607900118769099783,
]

RHO_SECONDS = 60.0


def rho(n: int, seconds: float = RHO_SECONDS) -> int | None:
    """A factor of the composite n by Brent's variant of Pollard rho, or None after `seconds`."""
    if n % 2 == 0:
        return 2
    rng = random.Random(n)
    t0 = time.time()
    while time.time() - t0 < seconds:
        y, c, m = rng.randrange(1, n), rng.randrange(1, n), 256
        g = r = q = 1
        x = ys = y
        while g == 1 and time.time() - t0 < seconds:
            x = y
            for _ in range(r):
                y = (y * y + c) % n
            k = 0
            while k < r and g == 1:
                ys = y
                for _ in range(min(m, r - k)):
                    y = (y * y + c) % n
                    q = q * abs(x - y) % n
                g = math.gcd(q, n)
                k += m
            r *= 2
        if g == n:
            g = 1
            while g == 1:
                ys = (ys * ys + c) % n
                g = math.gcd(abs(x - ys), n)
        if 1 < g < n:
            return g
    return None


# PARI/GP, only to find factors rho cannot (set PARI_GP=/path/to/gp); each prime it finds is printed for KNOWN.
GP = os.environ.get('PARI_GP')


def pari_factor(n: int) -> int | None:
    """A nontrivial factor of the composite n from PARI/GP's factor(), or None."""
    res = subprocess.run([GP, '-q', '-f'], input=f'default(parisizemax, 4000000000)\nF = factor({n}); '
                         'for(i = 1, #F~, print(F[i, 1]))\n', capture_output=True, text=True, check=True)
    ps = [int(t) for t in res.stdout.split()]
    for q in ps:
        if probable_prime(q) and q not in KNOWN:
            print(f'KNOWN += {q}', file=sys.stderr)
    return next((q for q in ps if 1 < q < n), None)


def factor(n: int, out: dict[int, int], rest: list[int]) -> None:
    """The prime factors of n into out; a composite part that rho cannot split into rest."""
    for q in KNOWN:
        while n % q == 0:
            out[q] = out.get(q, 0) + 1
            n //= q
    if n == 1 or probable_prime(n):
        out.update({n: out.get(n, 0) + 1} if n > 1 else {})
        return
    for q in range(2, 10**6):
        if n % q == 0:
            while n % q == 0:
                out[q] = out.get(q, 0) + 1
                n //= q
            if n == 1 or probable_prime(n):
                break
        if q * q > n:
            break
    if n == 1:
        return
    if probable_prime(n):
        out[n] = out.get(n, 0) + 1
        return
    d = rho(n)
    if d is None and GP:
        d = pari_factor(n)
    if d is None:
        rest.append(n)
        return
    factor(d, out, rest)
    factor(n // d, out, rest)


def certify(n: int, entries: list[tuple[int, int, list[tuple[int, int]]]], done: set[int]) -> None:
    if n == 2 or n in done:
        return
    fs: dict[int, int] = {}
    rest: list[int] = []
    factor(n - 1, fs, rest)
    # the smallest set of the largest-first primes is not needed: use every prime found, check F^2 > n
    qs = sorted(fs.items())
    f = math.prod(q**e for q, e in qs)
    if f * f <= n:
        raise SystemExit(f'{n}: the factored part of n - 1 has {f.bit_length()} bits, {n.bit_length() // 2 + 1} needed;'
                         f' unsplit: {[c.bit_length() for c in rest]} bits')
    for q, _ in qs:
        certify(q, entries, done)
    for a in range(2, n):
        if pow(a, n - 1, n) == 1 and all(math.gcd(pow(a, (n - 1) // q, n) - 1, n) == 1 for q, _ in qs):
            break
    else:
        raise SystemExit(f'no witness for {n}')
    entries.append((n, a, qs))
    done.add(n)


def main() -> None:
    cofactor = sys.argv[1] == '--cofactor'
    out = sys.argv[-1]
    numbers = [Q403] if cofactor else NUMBERS
    entries: list[tuple[int, int, list[tuple[int, int]]]] = []
    done: set[int] = set()
    for n in numbers:
        certify(n, entries, done)
    lines = [f'  Entry {n} {a} [{"; ".join(f"({q}, {e})" for q, e in qs)}]' for n, a, qs in entries]
    if cofactor:
        head = """(* Generated by proofs/bls12-381/tools/prime_cert.py --cofactor: do not edit. *)

(** * q403, the 403-bit prime factor of #E'(F_p2), is prime (B6, D-B-09)

    [CERT2]: Pocklington certificates as in [Math/Primes.v], checked by [check_cert] by computation. *)

From Stdlib Require Import ZArith List Znumtheory.
From Common Require Import Math.Prime.
Import ListNotations. Open Scope Z_scope.

Definition Q403 : Z := """ + str(Q403) + """.
"""
        name, thms = 'CERT2', 'Theorem q403_prime : prime Q403.\nProof. apply cert2_in. vm_compute. tauto. Qed.\n'
    else:
        head = """(* Generated by proofs/bls12-381/tools/prime_cert.py: do not edit. *)

(** * BLS12-381's p and r are prime (B1)

    [CERT]: Pocklington certificates (N, a, the factors of N - 1), each factor 2 or proven by an earlier entry,
    checked by [check_cert] ([Math/Prime.v]) by computation. *)

From Stdlib Require Import ZArith List Znumtheory.
From Common Require Import Math.Prime.
From BLS12381 Require Import Base.Params.
Import ListNotations. Open Scope Z_scope.
"""
        names = {P: 'p_prime : prime p', R: 'r_prime : prime r'}
        name = 'CERT'
        thms = '\n'.join(f'Theorem {names[n]}.\nProof. apply cert_in. vm_compute. tauto. Qed.\n' for n in NUMBERS)
    low = name.lower()
    sep = ';\n'
    with open(out, 'w') as f:
        f.write(f"""{head}
Definition {name} : list entry := [
{sep.join(lines)}].

Lemma {low}_ok : check_cert [] {name} = true.
Proof. vm_compute. reflexivity. Qed.

Lemma {low}_in N : In N (map en {name}) -> prime N.
Proof.
  intros H. apply in_map_iff in H. destruct H as (c & <- & Hc). exact (check_cert_ok {name} {low}_ok c Hc).
Qed.

{thms}""")
    print(f'wrote {out}: {len(entries)} entries')


if __name__ == '__main__':
    main()
