#!/usr/bin/env python3
"""The fixture's key, proofs and public inputs as Rocq terms of Spec/Groth16.v (B9).

    keys2rocq.py FIXTURE_DIR out.v

Reads snarkjs's verification_key.json, proof.json, public.json and, if present, proof_other_sighash.json and
public_other_sighash.json, and writes [VK : vkey], [PF], [XS] (and [PF2], [XS2]).  Points are affine: snarkjs
writes z = 1 (checked here); an F_p2 coordinate [c0, c1] is c0 + c1 u, Base.Params' (c0, c1).  Each Python value is
also checked with ref.groth16_verify, and the expected results are written as [EXPECT : list bool] for the cases
Spec/RunFixture.v runs: (VK, PF, XS), (VK, PF2, XS2), and the two crossed pairs.

Later (B9's second box) this tool also writes the key's constants that main uses.
"""

from __future__ import annotations

import json
import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[3]))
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


def main() -> None:
    fixture, out = Path(sys.argv[1]), Path(sys.argv[2])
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
    out.parent.mkdir(parents=True, exist_ok=True)
    text = '\n'.join(lines) + '\n'
    if not out.exists() or out.read_text() != text:  # unchanged: keep the file's time, so make does not rebuild
        out.write_text(text)
    print(f'{out}: {len(cases)} proofs, expected {expect}')


if __name__ == '__main__':
    main()
