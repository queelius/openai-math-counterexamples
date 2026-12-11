"""Produce candidate inverse columns for the exact Lean checks."""

from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
import check as source


def inverse(columns):
    pivots = {}

    def reduce(value, preimage):
        for index, (column, support) in sorted(pivots.items()):
            if value & (1 << index):
                value ^= column
                preimage ^= support
        return value, preimage

    for index, column in enumerate(columns):
        remaining, preimage = reduce(column, 1 << index)
        if not remaining:
            raise ValueError(f"Dependent column {index}")
        pivot = (remaining & -remaining).bit_length() - 1
        pivots[pivot] = remaining, preimage
    return [reduce(1 << index, 0)[1] for index in range(16)]


def cases():
    forms = [source.XI, source.ETA, source.XI ^ source.ETA]
    for a in range(4):
        for c in range(4):
            u = (a % 2) * source.XI ^ (c % 2) * source.ETA
            sig = source.sigma_matrix((a, c))
            rel = source.add(sig, source.identity())
            variants = []
            for v in forms:
                if not u or v == u:
                    variants.append([])
                    continue
                even = [
                    source.mul(source.power(u, i), source.power(v, j))
                    for i in (0, 2) for j in range(4)
                ]
                variants.append([
                    inverse(even + [source.apply(op, e) for e in even])
                    for op in (rel, sig)
                ])
            yield variants


def lean_array(value):
    if not isinstance(value, list):
        return str(value)
    return "#[" + ", ".join(lean_array(child) for child in value) + "]"


def main():
    print("namespace Family046\n")
    print("/-- Candidate inverses indexed by shift, second coordinate, and column family. -/")
    print("def relatorWitnesses : Array (Array (Array (Array Nat))) := #[")
    print(",\n".join("  " + lean_array(row) for row in cases()))
    print("]\n\nend Family046")


if __name__ == "__main__":
    main()
