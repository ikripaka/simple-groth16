#!/usr/bin/env python3
"""bn254.py's results on seeded random points, as a Rocq module: M6a's cross-check of the Rocq definitions
(theories/Tests/CrossCheck.v recomputes each with the Rocq definitions and compares).

    cross2rocq.py Module.v [--seed N] [--count N]

What it writes, for `count` cases each (from random.Random(seed)):
  - the constants: ATE_NAF, TWIST_B, FROB1[2], FROB1[3], FROB3[2], FROB3[3], kappa = 1/(3 xi), omega = N(FROB1[2]);
  - F_p2: random a, b with a b and conj(a);
  - E(F_p): random multiples P, Q of G1_GEN, the chord slope and P + Q, the tangent slope and 2P;
  - E'(F_p2): random points of the twist (not in G2: g2_random_point) and of G2, the same sums, psi(B) and the
    points the Miller loop adds at A-, F1 and F2 (multi_miller_loop_affine);
  - [k]B on the twist by double-and-add from the top bit, with its slopes in order;
  - the line of an affine step (affine_step, affine_line) as poly.from_tower of the sparse F_p12 element: its 12
    coefficients in w (F_p[w]/M);
  - pi^n(w) and pi^n(a) for a random a in F_p6 (a_0 + a_1 w^2 + ... + a_5 w^10), n = 1, 2, 3, as
    poly.from_tower of Fp12.frobenius.

An unchanged module is not rewritten.
"""

from __future__ import annotations

import argparse
import os
import random
import sys

sys.path.insert(0, os.path.dirname(os.path.dirname(os.path.dirname(os.path.dirname(os.path.abspath(__file__))))))

from groth.core import bn254 as B  # noqa: E402
from groth.core import poly  # noqa: E402

P = B.P


def zl(xs: list[int]) -> str:
    return '[' + '; '.join(str(x) for x in xs) + ']'


def f2(a: B.Fp2) -> str:
    return f'({a.c0}, {a.c1})'


def g1(pt: tuple[int, int]) -> str:
    return f'({pt[0]}, {pt[1]})'


def g2(pt: tuple[B.Fp2, B.Fp2]) -> str:
    return f'({f2(pt[0])}, {f2(pt[1])})'


def lst(items: list[str]) -> str:
    return '[' + ';\n   '.join(items) + ']'


def g1_slope(a: tuple[int, int], b: tuple[int, int]) -> int:
    if a[0] == b[0]:
        return 3 * a[0] * a[0] * pow(2 * a[1], P - 2, P) % P
    return (b[1] - a[1]) * pow(b[0] - a[0], P - 2, P) % P


def g2_slope(a: tuple[B.Fp2, B.Fp2], b: tuple[B.Fp2, B.Fp2]) -> B.Fp2:
    if a[0] == b[0]:
        return B.affine_double_slope(a)
    return B.affine_add_slope(a, b)


def bmul_slopes(pt: tuple[B.Fp2, B.Fp2], k: int) -> tuple[tuple[B.Fp2, B.Fp2] | None, list[B.Fp2]]:
    """[k] pt from the top bit, as GroupModel.tbm: double, then add pt for a set bit; the slopes in order."""
    r: tuple[B.Fp2, B.Fp2] | None = pt
    ss: list[B.Fp2] = []
    for bit in bin(k)[3:]:
        assert r is not None
        ss.append(g2_slope(r, r))
        r = B.g2_add(r, r)
        if bit == '1':
            assert r is not None and r[0] != pt[0]
            ss.append(g2_slope(r, pt))
            r = B.g2_add(r, pt)
    return r, ss


def sparse(Pt: tuple[int, int], coeffs: tuple[B.Fp2, B.Fp2]) -> B.Fp12:
    """affine_line's c0 + (c3 + c4 v) w as an Fp12."""
    c0, c3, c4 = B.affine_line(coeffs, Pt)
    return B.Fp12(B.Fp6(c0), B.Fp6(c3, c4))


def module(seed: int, count: int) -> str:
    rng = random.Random(seed)
    rp = lambda: rng.randrange(P)  # noqa: E731
    rf2 = lambda: B.Fp2(rp(), rp())  # noqa: E731
    out = [
        '(** Written by tools/cross2rocq.py (seed %d, %d cases): bn254.py\'s results on random points, for'
        % (seed, count),
        '    Tests/CrossCheck.v.  Do not edit. *)',
        '',
        'From Stdlib Require Import ZArith List.',
        'Import ListNotations.',
        'Open Scope Z_scope.',
        '',
    ]
    xi3 = (B.XI * 3).inv()
    omega = B.FROB1[2] * B.FROB1[2].conj()
    assert omega.c1 == 0
    out += [
        f'Definition cx_naf := {zl(B.ATE_NAF)}.',
        '(** TWIST_B, FROB1_2, FROB1_3, FROB3_2, FROB3_3, KAPPA *)',
        'Definition cx_consts := '
        + lst([f2(c) for c in (B.TWIST_B, B.FROB1[2], B.FROB1[3], B.FROB3[2], B.FROB3[3], xi3)])
        + '.',
        f'Definition cx_omega := {omega.c0}.',
        '',
    ]

    f2s = []
    for _ in range(count):
        a, b = rf2(), rf2()
        f2s.append(f'({f2(a)}, {f2(b)}, {f2(a * b)}, {f2(a.conj())})')
    out.append('(** (a, b, a b, conj a) *)')
    out.append(f'Definition cx_f2 :=\n  {lst(f2s)}.\n')

    g1s = []
    for _ in range(count):
        p_ = B.g1_mul(B.G1_GEN, rng.randrange(1, B.R))
        q_ = B.g1_mul(B.G1_GEN, rng.randrange(1, B.R))
        assert p_ is not None and q_ is not None and p_[0] != q_[0] and p_[1] != 0
        s, d = B.g1_add(p_, q_), B.g1_add(p_, p_)
        assert s is not None and d is not None
        g1s.append(f'({g1(p_)}, {g1(q_)}, {g1_slope(p_, q_)}, {g1(s)}, {g1_slope(p_, p_)}, {g1(d)})')
    out.append('(** E(F_p): (P, Q, chord slope, P + Q, tangent slope, 2P) *)')
    out.append(
        'Definition cx_g1 :=\n  ' + lst(g1s) + '.\n'
    )

    g2s, psis, muls = [], [], []
    for i in range(count):
        # half the points on the whole twist, half in G2
        if i % 2:
            p_ = B.g2_mul(B.G2_GEN, rng.randrange(1, B.R))
            q_ = B.g2_mul(B.G2_GEN, rng.randrange(1, B.R))
        else:
            p_, q_ = B.g2_random_point(rng), B.g2_random_point(rng)
        assert p_ is not None and q_ is not None and p_[0] != q_[0] and not p_[1].is_zero()
        s, d = B.g2_add(p_, q_), B.g2_add(p_, p_)
        assert s is not None and d is not None
        g2s.append(f'({g2(p_)}, {g2(q_)}, {f2(g2_slope(p_, q_))}, {g2(s)}, {f2(g2_slope(p_, p_))}, {g2(d)})')
        q1 = B.g2_frobenius(p_)
        q2 = B.g2_neg(B.g2_frobenius(q1))
        psis.append(f'({g2(p_)}, {g2(B.g2_neg(p_))}, {g2(q1)}, {g2(q2)})')
        k = rng.randrange(2, 2**64)
        r_, ss = bmul_slopes(p_, k)
        assert r_ is not None and r_ == B.g2_mul_unreduced(p_, k)
        muls.append(f'({k}%positive, {g2(p_)}, {lst([f2(x) for x in ss])}, {g2(r_)})')
    out.append("(** E'(F_p2): (P, Q, chord slope, P + Q, tangent slope, 2P) *)")
    out.append(
        'Definition cx_g2 :=\n  ' + lst(g2s) + '.\n'
    )
    out.append("(** The Miller loop's added points: (B, -B (A-), psi(B) (F1), -psi(psi(B)) (F2)) *)")
    out.append(
        'Definition cx_psi :=\n  ' + lst(psis) + '.\n'
    )
    out.append('(** (k, B, the slopes of double-and-add from the top bit, [k]B) *)')
    out.append(
        'Definition cx_mul :=\n  '
        + lst(muls)
        + '.\n'
    )

    lines = []
    for i in range(count):
        Pt = B.g1_mul(B.G1_GEN, rng.randrange(1, B.R))
        T = B.g2_random_point(rng)
        if i % 2:
            Q = B.g2_random_point(rng)
            lam = B.affine_add_slope(T, Q)
            _, coeffs = B.affine_step(T, lam, Q)
        else:
            lam = B.affine_double_slope(T)
            _, coeffs = B.affine_step(T, lam)
        val = poly.from_tower(sparse(Pt, coeffs))
        lines.append(f'({g1(Pt)}, {g2(T)}, {f2(lam)}, {zl(val)})')
    out.append('(** Lines: (P, T, lambda, the line yP + c3 xP w + c4 w^3 as 12 coefficients in w), c3 = -lambda,')
    out.append('    c4 = lambda xT - yT *)')
    out.append('Definition cx_lines :=\n  ' + lst(lines) + '.\n')

    frobs = []
    w = B.Fp12(B.Fp6(0), B.Fp6(1))
    for i in range(count):
        n = 1 + i % 3
        a = [rp() for _ in range(6)]
        ev = [0] * 12
        for j, c in enumerate(a):
            ev[2 * j] = c
        tw = poly.from_tower(w.frobenius(n))
        ta = poly.from_tower(poly.to_tower(ev).frobenius(n))
        frobs.append(f'({n}%nat, {zl(a)}, {zl(tw)}, {zl(ta)})')
    out.append('(** Frobenius: (n, a in F_p6, pi^n(w), pi^n(a), each as 12 coefficients in w) *)')
    out.append('Definition cx_frob :=\n  ' + lst(frobs) + '.\n')
    return '\n'.join(out)


def main() -> None:
    ap = argparse.ArgumentParser()
    ap.add_argument('out')
    ap.add_argument('--seed', type=int, default=20261218)
    ap.add_argument('--count', type=int, default=6)
    args = ap.parse_args()
    text = module(args.seed, args.count)
    if os.path.exists(args.out):
        with open(args.out) as f:
            if f.read() == text:
                return
    with open(args.out, 'w') as f:
        f.write(text)


if __name__ == '__main__':
    main()
