
#!/usr/bin/env python3
"""Converter tests, including transaction boundaries and causality."""

import unittest

from prepare_trace import parse, to_lean


class ConverterTest(unittest.TestCase):

    def test_two_concurrent_writers(self):
        normalized = parse({
            "txns": [
                {
                    "agent": 0,
                    "parents": [],
                    "patches": [[0, 0, "A"]],
                },
                {
                    "agent": 1,
                    "parents": [],
                    "patches": [[0, 0, "B"]],
                },
            ]
        })

        self.assertEqual(
            len(normalized["events"]), 2
        )
        self.assertEqual(
            normalized["events"][1]["parents"], []
        )
        self.assertIn(
            "insert 0", to_lean(normalized)
        )

    def test_delete_then_insert_maintains_local_dependency(self):
        data = {
            "txns": [
                {
                    "agent": 0,
                    "parents": [],
                    "patches": [[0, 0, "abc"]],
                },
                {
                    "agent": 1,
                    "parents": [0],
                    "patches": [[1, 1, "X"]],
                },
            ]
        }

        events = parse(data)["events"]

        self.assertEqual(len(events), 5)
        self.assertEqual(events[3]["type"], "delete")
        self.assertEqual(
            events[3]["parents"],
            [events[2]["id"]],
        )
        self.assertEqual(
            events[4]["parents"],
            [events[3]["id"]],
        )
        self.assertEqual(
            events[4]["position"], 1
        )

    def test_unicode_codepoints(self):
        norm = parse({
            "txns": [
                {
                    "agent": "bob",
                    "parents": [],
                    "patches": [[0, 0, "a😀b"]],
                }
            ]
        })

        self.assertEqual(
            [e["value"] for e in norm["events"]],
            list("a😀b"),
        )

    def test_stop_at_txn_boundary(self):
        norm = parse({
            "txns": [
                {
                    "agent": 0,
                    "parents": [],
                    "patches": [[0, 0, "hi"]],
                },
                {
                    "agent": 0,
                    "parents": [0],
                    "patches": [[2, 0, "!"]],
                },
            ]
        }, max_events=2)

        self.assertTrue(norm["truncated"])
        self.assertEqual(len(norm["events"]), 2)
        self.assertEqual(
            norm["completedTransactions"], 1
        )

    def test_oversize_first_transaction_emits_no_events(self):
        norm = parse({
            "txns": [
                {
                    "agent": 0,
                    "parents": [],
                    "patches": [[0, 0, "hello"]],
                },
                {
                    "agent": 1,
                    "parents": [0],
                    "patches": [[5, 0, "!"]],
                },
            ]
        }, max_events=3)

        self.assertEqual(norm["events"], [])
        self.assertEqual(
            norm["completedTransactions"], 0
        )
        self.assertEqual(norm["agents"], {})
        self.assertTrue(norm["truncated"])

    def test_multi_patch_transaction_not_partially_emitted(self):
        data = {
            "txns": [
                {
                    "agent": 0,
                    "parents": [],
                    "patches": [[0, 0, "A"]],
                },
                {
                    "agent": 1,
                    "parents": [0],
                    "patches": [
                        [1, 0, "X"],
                        [2, 0, "YZ"],
                    ],
                },
            ]
        }

        norm = parse(data, max_events=3)

        self.assertEqual(len(norm["events"]), 1)
        self.assertEqual(
            norm["completedTransactions"], 1
        )
        self.assertEqual(norm["agents"], {"0": 1})
        self.assertTrue(norm["truncated"])

    def test_exact_limit_includes_whole_transaction(self):
        norm = parse({
            "txns": [
                {
                    "agent": 0,
                    "parents": [],
                    "patches": [[0, 0, "abc"]],
                }
            ]
        }, max_events=3)

        self.assertEqual(len(norm["events"]), 3)
        self.assertEqual(
            norm["completedTransactions"], 1
        )
        self.assertFalse(norm["truncated"])

    def test_missing_parent_rejected(self):
        with self.assertRaisesRegex(ValueError, "parents"):
            parse({
                "txns": [
                    {
                        "agent": 0,
                        "patches": [[0, 0, "A"]],
                    }
                ]
            })

    def test_no_silent_invalid_position(self):
        with self.assertRaises(ValueError):
            parse({
                "txns": [
                    {
                        "agent": 0,
                        "parents": [],
                        "patches": [[-1, 0, "A"]],
                    }
                ]
            })


if __name__ == "__main__":
    unittest.main()
