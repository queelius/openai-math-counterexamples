"""Checks for the deterministic Lean data emitter."""
import json
from pathlib import Path
import unittest
from unittest.mock import patch
from tempfile import TemporaryDirectory

from render_rows import main, render


class RenderRowsTest(unittest.TestCase):
    def setUp(self):
        self.root = Path(__file__).resolve().parent
        self.document = json.loads((self.root.parent / "certificate.json").read_text())

    def test_frozen_lean_rows_reproduce(self):
        self.assertEqual(render(self.document), (self.root / "Data.lean").read_text())

    def test_missing_degree_is_rejected(self):
        self.document["degrees"].pop(5)
        with self.assertRaisesRegex(ValueError, "missing or out-of-order"):
            render(self.document)

    def test_noninteger_is_rejected(self):
        self.document["degrees"][0]["count"] = True
        with self.assertRaisesRegex(ValueError, "nonnegative integers"):
            render(self.document)

    def test_command_writes_the_frozen_data(self):
        input_path = self.root.parent / "certificate.json"
        with TemporaryDirectory() as work:
            output = Path(work) / "Data.lean"
            with patch("sys.argv", ["render_rows.py", str(input_path), str(output)]):
                main()
            self.assertEqual(output.read_text(), (self.root / "Data.lean").read_text())

    def test_unknown_schema_is_rejected(self):
        self.document["schema"] = "another-format"
        with self.assertRaisesRegex(ValueError, "schema"):
            render(self.document)


if __name__ == "__main__":
    unittest.main()
