#!/usr/bin/env python3
"""Check the two inputs and the partitions and traces in Appendices B and C."""
import csv
from fractions import Fraction as Q
import hashlib
import json
from pathlib import Path

if not __debug__:
    raise RuntimeError("Run with assertions enabled")

DATA = Path(__file__).resolve().parents[1] / "data"
CUTS = [1620, 1613, 1605, 1595, 1580, 1560, 1535, 1500, 1455, 1400,
        1340, 1260, 1160, 1060, 960, 860, 770, 690, 620, 550, 490,
        435, 390, 350, 320]
DIGESTS = {
    "section-cone.tsv": "cc45bbb8645eb137b4d2e8730fb48a3d7aa1f4b7ad57a082596e84d0691b945e",
    "wave.txt": "5c9cf2d0de7c0bf4f15db1829ac1bfffc9c5049f600cdd8d9f9bda1ae375e73c",
}


def lines(name):
    raw = (DATA / name).read_bytes()
    if hashlib.sha256(raw).hexdigest() != DIGESTS[name]:
        raise ValueError(f"Unexpected SHA-256 for {name}")
    return raw.decode("ascii").splitlines()


def rates():
    header, *rows = csv.reader(lines("section-cone.tsv"), delimiter="\t")
    assert header == ["left", "right", "amplitude_upper", "gamma", "depth"]
    assert len(rows) == 51
    end = Q(0)
    for left, right, upper, gamma, depth in rows[:-1]:
        assert end == Q(left) < Q(right) <= 32
        assert Q(right) - end == Q(32, 2**int(depth))
        assert 0 < Q(upper) <= 6 and Q(1, 20) <= Q(gamma) <= Q(3, 2)
        end = Q(right)
    assert max(int(row[-1]) for row in rows) == 11
    assert end == 32 and rows[-1] == ["32", "inf", "17/4", "3/2", "0"]
    print("Appendix B: 50 abutting intervals and the whole final ray")


def endpoint(vector):
    """Value at pi of an even Laurent polynomial stored at indices >= 0."""
    assert all(type(value) is int for value in vector)
    return 2 * sum((-1)**i * v for i, v in enumerate(vector)) - vector[0]


def normal_boundary(coeffs):
    for block in coeffs:
        for column in zip(*block, strict=True):
            assert endpoint(column) == 0


def waves():
    rows = [json.loads(line) for line in lines("wave.txt")]
    assert len(rows) == 26
    [d] = rows[0]
    assert len(d) == 32 and endpoint(d) == 0
    x, y, lam = rows[1]
    assert len(x) == len(y) == len(lam) == 7
    assert all(type(a) is int for a in lam)
    for parity, coeffs in enumerate((x, y)):
        normal_boundary(coeffs)
        for block in coeffs:
            assert len(block) == 51
            for vector in block:
                assert len(vector) == 13 and not any(vector[1-parity::2])
        for positions in zip(*coeffs, strict=True):
            for j, powers in enumerate(zip(*positions, strict=True)):
                if j != parity:
                    assert not sum((-1)**p * a for p, a in enumerate(powers))

    dimensions = []
    for index, (hi, lo, coeffs) in enumerate(rows[2:]):
        assert type(hi) is type(lo) is int and [hi, lo] == CUTS[index:index+2]
        assert len(coeffs) == 4
        normal_boundary(coeffs)
        dimensions.append(13 * (1 + 4500 // lo))
    assert max(dimensions) == 195
    for positions in zip(*rows[-1][2], strict=True):
        assert sum(endpoint(row) for row in positions) == 0
    print("Appendix C: 26 records, harmonic parities, normal and terminal traces,")
    print("24 frequency intervals, largest retained dimension 195")
    return rows


if __name__ == "__main__":
    rates()
    waves()
