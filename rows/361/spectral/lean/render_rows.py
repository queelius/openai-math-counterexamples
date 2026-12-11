"""Emit Lean data and kernel checks from the frozen Family 361 certificate."""
import argparse
from dataclasses import dataclass
import json
from pathlib import Path


@dataclass(frozen=True)
class Row:
    degree: int
    full_groups: int
    partial_take: int
    count: int
    weighted_num: int
    slack: int

    def lean(self):
        values = (
            self.degree, self.full_groups, self.partial_take,
            self.count, self.weighted_num, self.slack,
        )
        if any(type(value) is not int or value < 0 for value in values):
            raise ValueError("Row fields must be nonnegative integers")
        return "⟨" + ", ".join(map(str, values)) + "⟩"


def render(document):
    if document["schema"] != "family361-spectral-selection-v1":
        raise ValueError("Unexpected certificate schema")
    rows = [Row(**row) for row in document["degrees"]]
    first = document["full_cutoff"] + 1
    limit = document["last_degree"] + 1
    if not rows or [row.degree for row in rows] != list(range(first, limit)):
        raise ValueError("Certificate has missing or out-of-order degrees")

    lines = [
        "/- SPDX-License-Identifier: Apache-2.0. Generated from certificate.json. -/",
        "import Row", "", "namespace Family361", "",
    ]
    blocks = []
    for start in range(0, len(rows), 12):
        name = f"block{len(blocks)}"
        blocks.append(name)
        contents = ",\n  ".join(row.lean() for row in rows[start:start + 12])
        lines.extend([
            f"private def {name} : List Row := [",
            f"  {contents}]",
            "set_option maxRecDepth 32768 in",
            "set_option maxHeartbeats 0 in",
            f"private theorem {name}_ok : {name}.all (fun r => decide r.Valid) = true := by",
            "  decide +kernel", "",
        ])

    chain = " ++\n  ".join(blocks)
    proof = f"valid_of_check {blocks[0]}_ok"
    for name in blocks[1:]:
        proof = f"append_valid (\n    {proof}) (valid_of_check {name}_ok)"
    lines.extend([
        f"def sourceRows : List Row :=\n  {chain}", "",
        "private theorem checked_rows : ValidRows sourceRows :=",
        f"  {proof}", "",
        "theorem all_source_rows (row : Row) (membership : row ∈ sourceRows) : row.Valid :=",
        "  checked_rows row membership", "",
        "end Family361", "",
    ])
    return "\n".join(lines)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("certificate", type=Path)
    parser.add_argument("output", type=Path)
    arguments = parser.parse_args()
    document = json.loads(arguments.certificate.read_text(encoding="utf-8"))
    arguments.output.write_text(render(document), encoding="utf-8")


if __name__ == "__main__":
    main()
