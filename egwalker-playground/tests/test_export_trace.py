"""Tests of source generation, independent of the local Lean installation."""
import json
import sys
import tempfile
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / 'scripts'))
from export_trace import lean_command, write_lean_program


class LeanExporterTests(unittest.TestCase):
    def test_interpreted_mode_runs_inside_lean_project(self):
        with tempfile.TemporaryDirectory() as tmp:
            generated = Path(tmp) / 'LeanPlaygroundMain.lean'
            generated.write_text('def main : IO Unit := pure ()', encoding='utf-8')
            command, cwd = lean_command(generated, Path(tmp), 'interpreted')
            self.assertEqual(command[:4], ['lake', 'env', 'lean', '--run'])
            self.assertEqual(cwd, Path(tmp))
            self.assertFalse((Path(tmp) / 'lean-exe').exists())

    def test_large_trace_is_chunked_and_json_is_qualified(self):
        events = []
        for i in range(2000):
            events.append({
                'id': {'replica': 1, 'seq': i},
                'parents': [] if i == 0 else [{'replica': 1, 'seq': i - 1}],
                'type': 'insert', 'position': i, 'value': 'x',
            })
        norm = {'events': events}
        with tempfile.TemporaryDirectory() as tmp:
            target = Path(tmp) / 'LeanPlaygroundMain.lean'
            write_lean_program(norm, target)
            text = target.read_text(encoding='utf-8')
            self.assertIn('def playgroundChunk0 : EventGraph', text)
            self.assertIn('def playgroundChunk49 : EventGraph', text)
            self.assertNotIn('def playgroundChunk50 : EventGraph', text)
            self.assertIn('List.flatten [', text)
            self.assertIn('Lean.toJson step.eventId.replica', text)
            self.assertIn('Lean.Json.str', text)
            self.assertIn('replayEgWalkerTrace normalizedC2', text)
            self.assertEqual(text.count('op := .insert'), 2000)

    def test_mixed_ops_preserve_ids_and_parents(self):
        norm = {'events': [
            {'id': {'replica': 1, 'seq': 0}, 'parents': [],
             'type': 'insert', 'position': 0, 'value': 'A'},
            {'id': {'replica': 2, 'seq': 0},
             'parents': [{'replica': 1, 'seq': 0}],
             'type': 'delete', 'position': 0},
        ]}
        with tempfile.TemporaryDirectory() as tmp:
            target = Path(tmp) / 'LeanPlaygroundMain.lean'
            write_lean_program(norm, target)
            source = target.read_text(encoding='utf-8')
            self.assertIn('op := .delete 0', source)
            self.assertIn('parents := [{ replica := 1, seq := 0 }]', source)


if __name__ == '__main__':
    unittest.main()
