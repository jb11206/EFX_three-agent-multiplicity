"""Enumerate all labelled owner maps of the sharp integer witnesses."""
from itertools import product
import json


def instance(m):
    k = m - 4
    raw = ([3, 3 * k + 2, 3 * k + 1, 0] + [3] * k,
           [1, 3, 2, 0] + [0] * k,
           [2, 1, 3, 0] + [0] * k)
    return [[(1 << m) * value + (1 << g) for g, value in enumerate(row)]
            for row in raw]


def is_efx(values, owner):
    bundles = [[g for g, i in enumerate(owner) if i == j] for j in range(3)]
    for i, row in enumerate(values):
        own = sum(row[g] for g in bundles[i])
        for j, bundle in enumerate(bundles):
            if j == i:
                continue
            total = sum(row[g] for g in bundle)
            if any(own < total - row[g] for g in bundle):
                return False
    return True


def examples():
    for m in (6, 7, 8, 9):
        values = instance(m)
        fair = [a for a in product(range(3), repeat=m) if is_efx(values, a)]
        expected = [(0, 1, 2, j) + (0,) * (m - 4) for j in range(3)]
        if fair != expected:
            raise ValueError((m, fair, expected))
        yield dict(goods=m, valuations=values, all_owner_maps=3 ** m,
                   efx_owner_maps=fair)


if __name__ == "__main__":
    print(json.dumps(list(examples()), indent=2))
