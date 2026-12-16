#!/usr/bin/env python3
"""The fixture's key, proofs and public inputs as Rocq terms of Spec/Groth16.v (B9).

    keys2rocq.py FIXTURE_DIR out.v
    keys2rocq.py FIXTURE_DIR out.v --constants const.v

Reads snarkjs's verification_key.json, proof.json, public.json and, if present, proof_other_sighash.json and
public_other_sighash.json, and writes [VK : vkey], [PF], [XS] (and [PF2], [XS2]).  Points are affine: snarkjs
writes z = 1 (checked here); an F_p2 coordinate [c0, c1] is c0 + c1 u, Base.Params' (c0, c1).  Each Python value is
also checked with ref.groth16_verify, and the expected results are written as [EXPECT : list bool] for the cases
Spec/RunFixture.v runs: (VK, PF, XS), (VK, PF2, XS2), and the two crossed pairs.

With --constants it also writes [KC : kconst] of Keys/Constants.v: the constants main uses for this key
(pairing.Prover's: delta's lines, the window tables by step, the end's table) and b1, the compressed
pairing.gt_constants value of IC_1.  A table entry's six coefficients d_k of v^k = w^(2k) are written in the tower:
v^3 = 1 + u, so c_k = (d_k + d_(k+3), d_(k+3)).
"""

from __future__ import annotations

import argparse
import json
import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[3]))
from groth.bls12_381 import pairing as PC  # noqa: E402
from groth.bls12_381 import ref as B  # noqa: E402


def g1(pt: list[str]) -> tuple[int, int]:
    x, y, z = (int(v) for v in pt)
    assert z == 1, 'a G1 point with z != 1'
    return x, y


def g2(pt: list[list[str]]) -> tuple[tuple[int, int], tuple[int, int]]:
    (x0, x1), (y0, y1), (z0, z1) = ((int(a), int(b)) for a, b in pt)
    assert (z0, z1) == (1, 0), 'a G2 point with z != 1'
    return (x0, x1), (y0, y1)


def rq_g1(p: tuple[int, int]) -> str:
    return f'({p[0]}, {p[1]})'


def rq_g2(q: tuple[tuple[int, int], tuple[int, int]]) -> str:
    (x0, x1), (y0, y1) = q
    return f'(({x0}, {x1}), ({y0}, {y1}))'


def to_ref(p1=None, p2=None):
    if p1 is not None:
        return p1
    (x0, x1), (y0, y1) = p2
    return (B.Fp2(x0, x1), B.Fp2(y0, y1))


def rq_f6(d: list[int]) -> str:
    cs = [((d[k] + d[k + 3]) % B.P, d[k + 3] % B.P) for k in range(3)]
    return 'f6 ' + ' '.join(f'({a:#x}, {b:#x})' for a, b in cs)


def rq_hx6(d: list[int]) -> str:
    cs = [((d[k] + d[k + 3]) % B.P, d[k + 3] % B.P) for k in range(3)]
    return '(' + ', '.join(f'{x:#x}' for c in cs for x in c) + ')'


def rq_tab(name: str, tab: list[list[int]]) -> str:
    """One definition per window, in Keys/Hex.v's form (see there why)."""
    return f'Definition {name} : list hx6 := [\n  ' + ';\n  '.join(rq_hx6(a) for a in tab) + ']%hx.'


def constants(vk: dict, name: str) -> str:
    """The constants of pairing.Prover, as groth.bls12_381.verifier builds it."""
    gt = PC.gt_constants(vk['ic'], vk['gamma'])
    pr = PC.Prover(vk['delta'], B.miller_loop(vk['alpha'], vk['beta']), gt)
    assert pr.n == 1, 'one public input'
    plan, tabs = [], []
    for s in range(PC.N_STEPS):
        wins = []
        for i, lo, w in pr.plan.get(s, []):
            tabs.append(rq_tab(f'T{lo}', pr.tables[(s, (i, lo, w))]))
            wins.append(f'ZWin {lo} {w} (map of_hx6 T{lo})')
        plan.append('[' + '; '.join(wins) + ']')
    lines = '; '.join(f'(({a.c0:#x}, {a.c1:#x}), ({b.c0:#x}, {b.c1:#x}))' for a, b in pr.lines)
    _, lo, w = pr.top
    tabs.append(rq_tab('TAU', pr.taus))
    b1 = PC.compress(PC.easy(gt[1]))
    return '\n'.join([
        '(** Written by tools/keys2rocq.py from ' + name + ': the constants main uses for the key (B9). *)',
        'From Stdlib Require Import ZArith List.',
        'From BLS12381 Require Import Base.Params Spec.ZInst Keys.Constants Keys.Hex.',
        'Import ListNotations.',
        '',
        *tabs,
        f'Definition K_LINES : list (fp2 * fp2) := [{lines}]%Z.',
        f'Definition K_B1 : fp6 := ({rq_f6(b1)})%Z.',
        'Definition K_PLAN : list (list zwin) := [\n  ' + ';\n  '.join(plan) + ']%nat.',
        f'Definition K_TOP : zwin := (ZWin {lo} {w} (map of_hx6 TAU))%nat.',
        'Definition KC : kconst := KConst K_LINES K_B1 K_PLAN K_TOP.',
        '',
    ])


def write(out: Path, text: str) -> None:
    out.parent.mkdir(parents=True, exist_ok=True)
    if not out.exists() or out.read_text() != text:  # unchanged: keep the file's time, so make does not rebuild
        out.write_text(text)


def main() -> None:
    ap = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    ap.add_argument('fixture', type=Path)
    ap.add_argument('out', type=Path)
    ap.add_argument('--constants', type=Path)
    args = ap.parse_args()
    fixture, out = args.fixture, args.out
    vk = json.loads((fixture / 'verification_key.json').read_text())
    key = dict(alpha=g1(vk['vk_alpha_1']), beta=g2(vk['vk_beta_2']), gamma=g2(vk['vk_gamma_2']),
               delta=g2(vk['vk_delta_2']), ic=[g1(p) for p in vk['IC']])
    cases = []
    for suffix in ('', '_other_sighash'):
        pf, pub = fixture / f'proof{suffix}.json', fixture / f'public{suffix}.json'
        if pf.exists() and pub.exists():
            j = json.loads(pf.read_text())
            cases.append(((g1(j['pi_a']), g2(j['pi_b']), g1(j['pi_c'])), [int(v) for v in json.loads(pub.read_text())]))

    ref_vk = dict(alpha=key['alpha'], beta=to_ref(p2=key['beta']), gamma=to_ref(p2=key['gamma']),
                  delta=to_ref(p2=key['delta']), ic=key['ic'])
    runs = [(i, i) for i in range(len(cases))] + [(i, 1 - i) for i in range(len(cases)) if len(cases) == 2]
    expect = []
    for i, j in runs:
        (a, b, c), _ = cases[i]
        xs = cases[j][1]
        expect.append(B.groth16_verify(ref_vk, (a, to_ref(p2=b), c), xs))

    names = ['', '2']
    lines = [
        '(** Written by tools/keys2rocq.py from ' + fixture.name + ': the key, proofs and public inputs (B9). *)',
        'From Stdlib Require Import ZArith List.',
        'From BLS12381 Require Import Spec.Groth16.',
        'Import ListNotations.',
        'Open Scope Z_scope.',
        '',
        f"Definition VK : vkey := VKey {rq_g1(key['alpha'])} {rq_g2(key['beta'])} {rq_g2(key['gamma'])}",
        f"  {rq_g2(key['delta'])} [{'; '.join(rq_g1(p) for p in key['ic'])}].",
    ]
    for (pf, xs), n in zip(cases, names):
        a, b, c = pf
        lines.append(f'Definition PF{n} : proof := Proof {rq_g1(a)} {rq_g2(b)} {rq_g1(c)}.')
        lines.append(f"Definition XS{n} : list Z := [{'; '.join(str(x) for x in xs)}].")
    lines.append('(** ref.groth16_verify on (PF, XS), (PF2, XS2), (PF, XS2), (PF2, XS). *)')
    lines.append(f"Definition EXPECT : list bool := [{'; '.join('true' if e else 'false' for e in expect)}].")
    write(out, '\n'.join(lines) + '\n')
    print(f'{out}: {len(cases)} proofs, expected {expect}')
    if args.constants:
        write(args.constants, constants(ref_vk, fixture.name))
        print(f'{args.constants}: the constants')


if __name__ == '__main__':
    main()
