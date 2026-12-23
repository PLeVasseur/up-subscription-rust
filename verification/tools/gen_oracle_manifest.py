#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
"""Write verification/oracle.json (up-verify-harness-oracle-v1) for up-subscription-core C2.
Every argument is a small selector into the tables shared by oracle/runner.rs and Oracle.lean."""
import json, sys

def i(lo, hi, bounds=None):
    a = {"kind": "int", "min": lo, "max": hi}
    if bounds is not None:
        a["boundaries"] = bounds
    return a

WINDOW = [i(0, 1), i(0, 7), i(0, 1), i(0, 4)]
POLICY = [i(0, 1), i(0, 1), i(0, 1), i(0, 1), i(0, 1), i(0, 1), i(0, 1), i(0, 2), i(0, 2), i(0, 63)]
HOLDER = [i(0, 1, [1]), i(0, 5), i(0, 3), i(0, 2), *WINDOW, i(0, 1), i(0, 7)]
CALL = [i(0, 7), i(0, 2), i(0, 3), i(0, 3), *WINDOW, i(0, 3), i(0, 7)]
STATE = [i(0, 7), *HOLDER * 4, i(0, 2), i(0, 1), *WINDOW, *WINDOW, i(0, 2), i(0, 3), i(0, 1), i(0, 2),
         i(0, 1), i(0, 3), i(0, 1), i(0, 1), i(0, 3), i(0, 1), i(0, 3), i(0, 1), *CALL, i(0, 1), *CALL,
         i(0, 1), i(0, 5)]



def table(rows, ranges):
    """Arguments whose boundary cases are exactly `rows`, followed by random draws from `ranges`."""
    return [i(lo, hi, list(column)) for (lo, hi), column in zip(ranges, zip(*rows, strict=True), strict=True)]


def edited(base, *edits):
    """`base`, then one copy per edit with only the edited argument positions changed."""
    return [base] + [[e.get(n, v) for n, v in enumerate(base)] for e in edits]


# version, authority class, service, instance, major, resource: a valid v4 topic, then one row per reason.
TOPIC_ROWS = edited([1, 2, 1, 1, 1, 3], {0: 0}, {1: 3}, {1: 1}, {1: 0}, {0: 0, 1: 0}, {3: 0}, {0: 0, 3: 3}, {3: 3},
                    {2: 2}, {0: 0, 4: 2}, {4: 2}, {5: 2}, {5: 4})
# version, kind, local class, source, sink, topic (class, service, instance, major, resource), shared authority,
# window, ttl: a valid v4 Subscribe, then rows that each break one rule or sit just inside it. The last
# rows are valid relays that differ from the first in one topic field: service 9 and 10, resource, major.
RELAY_ROWS = edited([1, 0, 2, 1, 2, 2, 1, 1, 1, 3, 0, 1, 3, 1, 3, 3], {0: 0}, {1: 1}, {0: 0, 1: 1}, {2: 0}, {2: 1},
                    {2: 3}, {3: 0}, {3: 4}, {3: 3}, {5: 0}, {5: 1}, {5: 3}, {4: 0}, {4: 4}, {4: 3}, {9: 2}, {7: 0},
                    {0: 0, 7: 3}, {10: 1, 4: 1}, {10: 1}, {4: 1}, {15: 0}, {15: 1}, {15: 4}, {15: 5}, {15: 6}, {12: 6},
                    {12: 7}, {12: 7, 1: 1}, {11: 0, 13: 0}, {6: 3}, {6: 4}, {6: 4, 1: 1}, {9: 5}, {8: 0}, {8: 2})

OPS = [
    {"op": "codes", "count": 600, "args": [i(0, 1, [0, 1, 0, 1]), i(0, 2, [0, 1, 2, 0]),
                                          i(0, 1, [0, 0, 1, 1]), i(0, 5, [0, 0, 1, 4])]},
    {"op": "ttl", "count": 100, "args": [i(0, 6, [0, 1, 2, 3, 4, 5, 6])]},
    {"op": "topic", "count": 1500, "args": table(TOPIC_ROWS, [(0, 1), (0, 3), (0, 4), (0, 3), (0, 2), (0, 5)])},
    {"op": "admits", "count": 300, "args": [i(0, 1, [0, 0, 1, 1]), i(0, 1, [1, 1, 1, 0]), i(5, 7, [7, 6, 7, 7]),
                                           i(0, 1), i(0, 4)]},
    {"op": "relay", "count": 6000, "args": table(RELAY_ROWS, [
        (0, 1), (0, 1), (2, 2), (1, 2), (1, 2), (2, 2), (0, 4), (0, 2), (0, 1), (2, 5), (0, 1), (0, 1), (0, 7),
        (0, 1), (0, 4), (0, 6)])},
    {"op": "window", "count": 1200, "args": [*WINDOW, *WINDOW, i(0, 7)]},
    {"op": "table", "count": 2500, "args": [*POLICY, i(0, 3, [0, 3]), *HOLDER * 4, i(0, 5), i(0, 5), i(0, 7),
                                           *WINDOW, i(0, 2), *HOLDER]},
    {"op": "sample", "count": 800, "args": [*POLICY, i(0, 7), *HOLDER]},
    {"op": "call", "count": 800, "args": [*POLICY, i(0, 1), *CALL, i(0, 7), i(0, 4), i(0, 4)]},
    {"op": "state", "count": 1500, "args": [*POLICY, *STATE, i(0, 7), i(0, 1), i(0, 1), *WINDOW, i(0, 2),
                                           *WINDOW, i(0, 4), i(0, 4), i(0, 2)]},
]

BRANCHES = {
    "codes": ["off", "pending", "active", "missing", "unknown"],
    "ttl": ["valid", "invalid"],
    "topic": ["valid", "invalid_authority", "wildcard_authority", "local_authority", "zero_instance",
              "wildcard_instance", "wildcard_service", "wildcard_major", "method_resource", "wildcard_resource"],
    "admits": ["admitted", "rejected"],
    "relay": ["start", "stop", "source_authority", "source_instance", "sink_authority", "sink_instance", "topic",
              "shared_instance", "zero_ttl", "ttl_too_long", "expiration_too_late"],
    "window": ["covered", "uncovered"],
    "table": ["none", "joined", "full"],
    "sample": ["due", "held", "absent"],
    "call": ["live", "timed_out", "queued", "superseded"],
    "state": ["needs_start_reset", "needs_start_denied", "covered_reset", "covered_denied"],
}

def main(out: str, case: str, field: str) -> None:
    m = {"schema": "up-verify-harness-oracle-v1", "seed": "0xC2501B5C21",
         "rust_runner": "oracle/runner.rs", "lean_project": "oracle/lean", "lean_exe": "oracle",
         "lean_stage": ["../proofs/UPProtocol"], "ops": OPS, "required_branches": BRANCHES,
         "mutant": {"patch": "oracle/mutant.patch", "case": case, "field": field}}
    with open(out, "w", encoding="utf-8") as fh:
        fh.write(json.dumps(m, indent=1) + "\n")

if __name__ == "__main__":
    main(sys.argv[1], sys.argv[2] if len(sys.argv) > 2 else "0000001", sys.argv[3] if len(sys.argv) > 3 else "v")
