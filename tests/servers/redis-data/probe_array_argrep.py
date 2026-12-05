#!/usr/bin/env python3
"""Probe ARGREP key start end EXACT pattern [WITHVALUES] [LIMIT count] on the pinned Redis
8.12.0 image.

These checks are empirical and independent of Lean: they never run the Lean model. Each
expected reply comes from a short Python reading of the profile in
`docs/projects/redis-c1/experimental/array-argrep.toml`, built on the ARSCAN probe's reading
(`probe_array_arscan.expected`) over a shadow copy of the array values this probe wrote itself.
Most groups also compare ARGREP with the server's own ARSCAN reply on the same range. A passing
run samples the server; it is not a refinement proof of `src/t_array.c`. Group `parser`
records upstream keyword and option handling, which the typed model leaves out.
"""

import json
import os
from pathlib import Path
import random
import subprocess
from tempfile import TemporaryDirectory

from check import C1, Client, connect
from probe_array_arscan import (INVALID_INDEX, NOT_INTEGER, NOT_POSITIVE, RESERVED, SIGNED,
                                SYNTAX, TOP, WRONG_TYPE, Probe, b, drain_hello, read_exact,
                                readonly)
from probe_array_arscan import expected as scan_expected


ARITY = {"error": "ERR wrong number of arguments for 'argrep' command"}

COUNTS = {}
# A deliberately wrong reading, to show that the probe discriminates (see `mutations` in the
# record). Unset for the real run.
MUTATION = os.environ.get("ARGREP_PROBE_MUTATION", "")
MUTATIONS = ["nocase", "numeric", "cstring", "prefix", "holes-as-empty", "limit-before-filter",
             "limit-plus-one", "flat-pairs", "lookup-first", "no-reverse"]


def number(value):
    try:
        return float(value)
    except ValueError:
        return None


def equal(value, pattern):
    """EXACT without NOCASE: byte equality. The mutations are plausible wrong readings."""
    if MUTATION == "nocase":
        return value.lower() == pattern.lower()
    if MUTATION == "numeric" and number(value) is not None and number(pattern) is not None:
        return number(value) == number(pattern)
    if MUTATION == "cstring":
        return value.split(b"\0")[0] == pattern.split(b"\0")[0]
    if MUTATION == "prefix":
        return value.startswith(pattern)
    return value == pattern


# --- The Python reading of the profile -------------------------------------------------

def expected(shadow, start, stop, pattern, withvalues=False, limit=None, kind="array"):
    """The reply for canonical integer arguments against one key: ARSCAN's checks in ARSCAN's
    order, then ARSCAN's pairs filtered by EXACT, then LIMIT, then the reply shape."""
    if MUTATION == "lookup-first" and kind not in ("array", "missing"):
        return WRONG_TYPE
    checked = scan_expected(shadow, start, stop, limit, kind)
    if isinstance(checked, dict):
        return checked
    pairs = scan_expected(shadow, start, stop, None, kind)
    if MUTATION == "no-reverse":
        pairs = sorted(pairs, key=lambda pair: decode_index(pair[0]))
    if MUTATION == "limit-before-filter" and limit is not None:
        pairs = pairs[:limit]
    hits = [pair for pair in pairs if equal(bytes(pair[1]["bulk"]), pattern)]
    if limit is not None:
        hits = hits[:limit + (1 if MUTATION == "limit-plus-one" else 0)]
    if not withvalues:
        return [index for index, _ in hits]
    if MUTATION == "flat-pairs":
        return [item for pair in hits for item in pair]
    return hits


def decode_index(reply):
    return int(bytes(reply["bulk"])) if isinstance(reply, dict) else reply


# --- Probe plumbing ---------------------------------------------------------------------

class GrepProbe(Probe):
    def count(self, group):
        COUNTS[group] = COUNTS.get(group, 0) + 1

    def grep(self, group, key, start, stop, pattern, withvalues=False, limit=None,
             kind="array", order="exact-first"):
        argv = [b"ARGREP", key, b(start), b(stop)]
        options = ([b"WITHVALUES"] if withvalues else []) + \
            ([b"LIMIT", b(limit)] if limit is not None else [])
        if order == "exact-first":
            argv += [b"EXACT", pattern] + options
        else:
            argv += options + [b"EXACT", pattern]
        got = self.client.request(*argv)
        want = expected(self.shadow.get(key, {}), start, stop, pattern, withvalues, limit, kind)
        assert got == want, (group, argv, got, want)
        self.count(group)
        return got

    def grep_agrees_with_arscan(self, group, key, start, stop, pattern, limit=None):
        """The server's own ARSCAN on the same range, filtered by byte equality and cut by
        LIMIT, is the server's ARGREP WITHVALUES reply; the plain reply is its indices."""
        scanned = self.client.request(b"ARSCAN", key, b(start), b(stop))
        assert isinstance(scanned, list), scanned
        hits = [pair for pair in scanned if bytes(pair[1]["bulk"]) == pattern]
        if limit is not None:
            hits = hits[:limit]
        tail = [b"LIMIT", b(limit)] if limit is not None else []
        argv = [b"ARGREP", key, b(start), b(stop), b"EXACT", pattern]
        assert self.client.request(*argv, b"WITHVALUES", *tail) == hits, (argv, hits)
        assert self.client.request(*argv, *tail) == [index for index, _ in hits], argv
        self.count(group + ".arscan")


# --- Groups -----------------------------------------------------------------------------

# Values chosen so that EXACT has to tell apart case, NUL bytes, blanks, numeric spellings,
# signs and lengths. By `src/sparsearray.c` lines 805-947 the canonical integers take the
# immediate integer encoding, "1.0", "1.5", "-0.0" and "0.5" the immediate float encoding,
# short strings the inline small-string encoding and the rest a heap string. The encodings
# are a reading of the source; the probe observes bytes only.
SEAM_VALUES = [b"a", b"A", b"a\x00", b"\x00a", b"a\x00b", b"a ", b" a", b"", b"1", b"01",
               b"+1", b"1.0", b"1.00", b"1.5", b"-0", b"0", b"-0.0", b"0.0", b"0.5", b"1e0",
               b"4611686018427387903", b"4611686018427387904", b"-4611686018427387905",
               b"\xff", b"abcdefg", b"abcdefgh", b"ABCDEFGH", b"x" * 200, b"a", b"1", b""]
EXTRA_PATTERNS = [b"b", b"a\x00\x00", b"1.50", b"x" * 199, b"x" * 201, b"abcdefg\x00",
                  b"\x00", b"aa", b"0x1", b"1 ", b"-1", b"NaN"]


def seams(probe):
    """EXACT is byte equality: every stored value and near miss, both directions, both
    shapes. Repeated values (a, 1, empty) give several matches."""
    key = b"seams"
    for position, value in enumerate(SEAM_VALUES):
        probe.arset(key, 2 * position + 1, value)
    patterns = sorted(set(SEAM_VALUES) | set(EXTRA_PATTERNS))

    def greps():
        for pattern in patterns:
            for start, stop in ((0, 100), (100, 0)):
                for withvalues in (False, True):
                    probe.grep("seams", key, start, stop, pattern, withvalues)
            probe.grep_agrees_with_arscan("seams", key, 0, 100, pattern)

    readonly(probe, "seams", [key], greps)
    # Spot checks that do not go through the reading.
    req = probe.client.request
    assert req(b"ARGREP", key, b"0", b"100", b"EXACT", b"a") == [1, 57]
    assert req(b"ARGREP", key, b"0", b"100", b"EXACT", b"1") == [17, 59]
    assert req(b"ARGREP", key, b"0", b"100", b"EXACT", b"1.0") == [23]
    assert req(b"ARGREP", key, b"0", b"100", b"EXACT", b"a\x00") == [5]
    assert req(b"ARGREP", key, b"100", b"0", b"EXACT", b"", b"WITHVALUES") == [
        [61, {"bulk": []}], [15, {"bulk": []}]]


def holes(probe):
    """Holes never match, not even the empty pattern; occupied empty bytes do. A deleted
    match leaves a hole."""
    key = b"holes"
    for index, value in ((1, b""), (2, b"v"), (4, b""), (7, b"v"), (9, b""), (5000, b"")):
        probe.arset(key, index, value)
    probe.ardel(key, 4, 7)

    def greps():
        for start, stop in ((0, 12), (12, 0), (3, 8), (8, 3), (4, 4), (7, 7), (0, 6000)):
            for pattern in (b"", b"v"):
                probe.grep("holes", key, start, stop, pattern)
                probe.grep("holes", key, start, stop, pattern, True)
            # The ARGETRANGE nulls in the window are holes, and none of them is a match.
            cells = probe.client.request(b"ARGETRANGE", key, b(start), b(stop))
            step = 1 if start <= stop else -1
            if MUTATION == "holes-as-empty":
                want = [start + step * n for n, cell in enumerate(cells)
                        if cell is None or cell == {"bulk": []}]
            else:
                want = [start + step * n for n, cell in enumerate(cells)
                        if cell == {"bulk": []}]
            assert probe.client.request(b"ARGREP", key, b(start), b(stop), b"EXACT", b"") == \
                want, (start, stop, cells)
            probe.count("holes.argetrange")

    readonly(probe, "holes", [key], greps)


def direction(probe):
    """Forward, reversed and singleton ranges over dense and sparse slices, slice boundaries
    and the superdir, with values from a small alphabet so ranges hold several matches."""
    key = b"layout"
    alphabet = [b"p", b"q", b"P", b""]
    probe.arset(key, 0, *(alphabet[i % 3] for i in range(40)))
    probe.ardel(key, 3, 4, 17, 39)
    probe.arset(key, 4095, b"p", b"q", b"p")
    probe.arset(key, 8191, b"q", b"p")
    probe.arset(key, 20000, b"p")
    for n, index in enumerate((2**30, 2**40 + 7, SIGNED - 1, SIGNED, SIGNED + 1, TOP - 1, TOP)):
        probe.arset(key, index, alphabet[n % 4])
    occupied = sorted(probe.shadow[key])
    points = sorted({0, 2, 3, 5, 38, 40, 4094, 4096, 4097, 8190, 8192, 20000, 20001,
                     2**30, 2**40 + 6, SIGNED - 1, SIGNED, TOP - 1, TOP})

    def greps():
        for start in points:
            for stop in points:
                for pattern in (b"p", b"q"):
                    probe.grep("direction", key, start, stop, pattern)
        for index in occupied + [3, 4, 4096 + 2]:
            probe.grep("direction.singleton", key, index, index, b"p", True)
        for start, stop in ((0, TOP), (TOP, 0), (4090, 8200), (8200, 4090), (SIGNED - 5, TOP)):
            for pattern in (b"p", b"q", b"P", b""):
                probe.grep_agrees_with_arscan("direction", key, start, stop, pattern)

    readonly(probe, "direction", [key], greps)


def limit(probe):
    """LIMIT counts matches, after the filter: non-matching slots lead in both directions."""
    key = b"limit"
    for index, value in ((0, b"n"), (1, b"n"), (2, b"m"), (3, b"n"), (4, b"m"), (6, b"m"),
                         (7, b"n"), (8, b"n"), (SIGNED, b"m"), (TOP - 1, b"n"), (TOP, b"n")):
        probe.arset(key, index, value)
    matches = sum(value == b"m" for value in probe.shadow[key].values())

    def greps():
        for start, stop in ((0, TOP), (TOP, 0), (0, 8), (8, 0), (1, 3), (3, 1), (5, 5)):
            for withvalues in (False, True):
                full = probe.grep("limit", key, start, stop, b"m", withvalues)
                for count in (1, 2, matches - 1, matches, matches + 1, 1000, SIGNED - 1):
                    got = probe.grep("limit", key, start, stop, b"m", withvalues, count)
                    assert got == full[:count]
            for count in (1, 2, 3):
                probe.grep_agrees_with_arscan("limit", key, start, stop, b"m", count)
        # The spot check that LIMIT is not applied to the visited slots first.
        req = probe.client.request
        assert req(b"ARGREP", key, b"0", b"8", b"EXACT", b"m", b"LIMIT", b"1") == [2]
        assert req(b"ARGREP", key, b"8", b"0", b"EXACT", b"m", b"LIMIT", b"2") == [6, 4]
        probe.count("limit")
        probe.count("limit")

    readonly(probe, "limit", [key], greps)


def shape(probe):
    """WITHVALUES nests [index, value]; an index above LLONG_MAX is a bulk string in RESP2 and
    a big number in RESP3; the order of LIMIT, WITHVALUES and EXACT does not matter."""
    key = b"shape"
    probe.arset(key, 3, b"w")
    probe.arset(key, SIGNED + 1, b"w")
    probe.arset(key, TOP, b"w")

    def greps():
        for withvalues in (False, True):
            for count in (None, 1, 2):
                for order in ("exact-first", "options-first"):
                    probe.grep("shape", key, TOP, 0, b"w", withvalues, count, order=order)
                    probe.grep("shape", key, 0, TOP, b"w", withvalues, count, order=order)

    readonly(probe, "shape", [key], greps)
    resp2 = (b"*2\r\n*2\r\n$20\r\n18446744073709551614\r\n$1\r\nw\r\n"
             b"*2\r\n$19\r\n9223372036854775809\r\n$1\r\nw\r\n")
    resp3 = (b"*2\r\n*2\r\n(18446744073709551614\r\n$1\r\nw\r\n"
             b"*2\r\n(9223372036854775809\r\n$1\r\nw\r\n")
    command = (b"*9\r\n$6\r\nARGREP\r\n$5\r\nshape\r\n$20\r\n18446744073709551614\r\n$1\r\n0\r\n"
               b"$5\r\nEXACT\r\n$1\r\nw\r\n$10\r\nWITHVALUES\r\n$5\r\nLIMIT\r\n$1\r\n2\r\n")
    with connect(probe.path) as raw:
        raw.sendall(command)
        assert read_exact(raw, len(resp2)) == resp2
        raw.sendall(b"*2\r\n$5\r\nHELLO\r\n$1\r\n3\r\n")
        drain_hello(raw)
        raw.sendall(command)
        assert read_exact(raw, len(resp3)) == resp3
        raw.sendall(b"*6\r\n$6\r\nARGREP\r\n$7\r\nmissing\r\n$1\r\n0\r\n$1\r\n9\r\n"
                    b"$5\r\nEXACT\r\n$1\r\nw\r\n")
        assert read_exact(raw, 4) == b"*0\r\n"
    for _ in range(3):
        probe.count("shape.resp")


def precedence(probe):
    """start, then end, then LIMIT, then WRONGTYPE, then a missing key: on every key kind,
    with and without WITHVALUES, whether or not the pattern would match."""
    probe.arset(b"prec-array", 1, b"v")
    assert probe.client.request(b"SET", b"prec-string", b"v") == "OK"
    assert probe.client.request(b"HSET", b"prec-hash", b"f", b"v") == 1
    keys = [(b"prec-missing", "missing"), (b"prec-string", "string"), (b"prec-hash", "hash"),
            (b"prec-array", "array")]
    starts = [0, -1, RESERVED]
    stops = [5, -1, 2**64]
    limits = [None, 1, 0, -1, SIGNED, -SIGNED - 1]

    def greps():
        for key, kind in keys:
            for start in starts:
                for stop in stops:
                    for count in limits:
                        for pattern, withvalues in ((b"v", False), (b"x", True)):
                            probe.grep("precedence", key, start, stop, pattern, withvalues,
                                       count, kind)

    readonly(probe, "precedence", [k for k, _ in keys], greps)
    assert probe.client.request(b"EXISTS", b"prec-missing") == 0


def bounds(probe):
    """Endpoint conversion as ARSCAN's: the largest index, UINT64_MAX, signed values and the
    unsigned fallback for negatives below LLONG_MIN."""
    key = b"bounds"
    for index in (0, 1, 2, SIGNED - 1, SIGNED, TOP):
        probe.arset(key, index, b"k")
    endpoints = [0, 2, SIGNED, TOP, RESERVED, 2**64, -1, -SIGNED, -SIGNED - 1,
                 -(2**64) + 2, -(2**64) + 1, -(2**64)]

    def greps():
        for start in endpoints:
            for stop in endpoints:
                probe.grep("bounds", key, start, stop, b"k")

    readonly(probe, "bounds", [key], greps)


def sampled(probe):
    """Seeded random arrays, ranges, patterns and LIMITs against the reading and the server's
    own ARSCAN."""
    rng = random.Random(1188)
    values = [b"", b"a", b"A", b"a\x00", b"1", b"01", b"1.0", b"long value 12"]
    for trial in range(25):
        key = b(f"grep{trial}")
        base = rng.choice([0, 4096 * rng.randrange(1, 50), 2**40, SIGNED - 2000, TOP - 5000])
        for _ in range(rng.randrange(1, 50)):
            index = min(TOP, base + rng.randrange(0, 9000))
            run = rng.randrange(1, 20)
            index = min(index, TOP - run)
            probe.arset(key, index, *(rng.choice(values) for _ in range(run)))
        for _ in range(rng.randrange(0, 15)):
            probe.ardel(key, rng.choice(sorted(probe.shadow[key])))
            if key not in probe.shadow:
                break
        if key not in probe.shadow:
            continue
        occupied = sorted(probe.shadow[key])

        def point():
            choice = rng.random()
            if choice < 0.5:
                return min(TOP, max(0, rng.choice(occupied) + rng.choice([-1, 0, 0, 1])))
            if choice < 0.9:
                return min(TOP, base + rng.randrange(0, 9500))
            return rng.choice([0, TOP, -SIGNED - 1])

        def greps():
            for _ in range(40):
                start, stop, pattern = point(), point(), rng.choice(values + [b"b"])
                count = rng.choice([None, None, 1, 2, 5])
                probe.grep("sampled", key, start, stop, pattern, rng.random() < 0.5, count)
                if rng.random() < 0.25:
                    probe.grep_agrees_with_arscan("sampled", key, start, stop, pattern, count)

        readonly(probe, "sampled", [key], greps)


def parser(probe):
    """Upstream keyword and option handling: recorded, not modeled."""
    key = b"parse"
    probe.arset(key, 0, b"a")
    probe.arset(key, 1, b"A")
    probe.arset(key, 2, b"a")
    assert probe.client.request(b"SET", b"parse-string", b"s") == "OK"

    def req(*argv):
        probe.count("parser")
        return probe.client.request(*argv)

    def checks():
        grep = [b"ARGREP", key, b"0", b"9"]
        # Keywords are strcasecmp'd: case-insensitive, and compared only up to a NUL byte.
        for word in (b"exact", b"Exact", b"EXACT\x00junk"):
            assert req(*grep, word, b"a") == [0, 2], word
        assert req(*grep, b"EXACT", b"a", b"withvalues", b"limit\x00x", b"1") == \
            [[0, {"bulk": [97]}]]
        # Options before or after the predicate; WITHVALUES twice; LIMIT twice, the last wins,
        # but a bad earlier LIMIT is reported first.
        assert req(*grep, b"LIMIT", b"1", b"WITHVALUES", b"EXACT", b"a") == [[0, {"bulk": [97]}]]
        assert req(*grep, b"EXACT", b"a", b"WITHVALUES", b"WITHVALUES") == \
            [[0, {"bulk": [97]}], [2, {"bulk": [97]}]]
        assert req(*grep, b"EXACT", b"a", b"LIMIT", b"1", b"LIMIT", b"5") == [0, 2]
        assert req(*grep, b"EXACT", b"a", b"LIMIT", b"0", b"LIMIT", b"x") == NOT_POSITIVE
        assert req(*grep, b"EXACT", b"a", b"LIMIT", b"x", b"LIMIT", b"0") == NOT_INTEGER
        # LIMIT uses strict long long parsing.
        for token in (b"+1", b"01", b" 1", b"1.0", b"", b"abc"):
            assert req(*grep, b"EXACT", b"a", b"LIMIT", token) == NOT_INTEGER, token
        # Predicate and option errors come after both endpoints and before the key lookup.
        assert req(*grep, b"WITHVALUES", b"LIMIT", b"1") == SYNTAX
        assert req(*grep, b"EXACT", b"a", b"WITHVALUES", b"EXACT") == SYNTAX
        assert req(*grep, b"EXACT", b"a", b"FOO") == SYNTAX
        assert req(b"ARGREP", b"parse-string", b"0", b"9", b"EXACT", b"a", b"FOO") == SYNTAX
        assert req(b"ARGREP", b"parse-string", b"0", b"9", b"EXACT", b"a", b"LIMIT", b"x") == \
            NOT_INTEGER
        assert req(b"ARGREP", key, b"-1", b"9", b"EXACT", b"a", b"FOO") == INVALID_INDEX
        assert req(b"ARGREP", key, b"0", b"-1", b"FOO", b"a") == INVALID_INDEX
        # Fewer than six arguments: the dispatcher's arity error (arity -6), before endpoints.
        assert req(*grep, b"EXACT") == ARITY
        assert req(b"ARGREP", key, b"-1", b"9", b"EXACT") == ARITY
        # A pattern spelled like an integer is still compared as bytes.
        probe.arset(key, 5, b"7")
        probe.arset(key, 6, b"07")
        assert req(*grep, b"EXACT", b"7") == [5]
        assert req(*grep, b"EXACT", b"07") == [6]
        probe.ardel(key, 5, 6)
        info = req(b"COMMAND", b"INFO", b"argrep")[0]
        assert bytes(info[0]["bulk"]) == b"argrep" and info[1] == -6
        flags = {item if isinstance(item, str) else bytes(item["bulk"]).decode()
                 for item in info[2]}
        assert flags == {"readonly"}, flags

    checks()
    readonly(probe, "parser", [key, b"parse-string"],
             lambda: [req(b"ARGREP", key, b"0", b"9", b"EXACT", b"a") for _ in range(3)])


def main():
    reference = json.loads((C1 / "reference.json").read_text())
    assert reference["release"] == "8.12.0"
    runtime = reference["runtime"]
    with TemporaryDirectory(prefix="redis-array-argrep-") as directory:
        container = subprocess.check_output([
            "docker", "run", "--rm", "-d", "--network", "host", "--platform", runtime["platform"],
            "--entrypoint", "redis-server", "--user", f"{os.getuid()}:{os.getgid()}",
            "--mount", f"type=bind,src={directory},dst=/probe", runtime["image"],
            "--port", "0", "--unixsocket", "/probe/redis.sock", "--unixsocketperm", "700",
            "--save", "", "--appendonly", "no",
        ], text=True).strip()
        try:
            path = Path(directory) / "redis.sock"
            with connect(path) as connection:
                client = Client(connection)
                with client.input:
                    server = bytes(client.request(b"INFO", b"server")["bulk"]).splitlines()
                    assert {b"redis_version:8.12.0", b"redis_mode:standalone",
                            b"arch_bits:64"} <= set(server)
                    probe = GrepProbe(client)
                    probe.path = path
                    for scenario in (seams, holes, direction, limit, shape, precedence, bounds,
                                     sampled, parser):
                        scenario(probe)
                        print(f"Redis 8.12.0 ARGREP probe passed: {scenario.__name__}",
                              flush=True)
        finally:
            subprocess.run(["docker", "rm", "-f", container], check=True,
                           stdout=subprocess.DEVNULL)
    print("ARGREP probe counters:", json.dumps(dict(sorted(COUNTS.items()))), flush=True)


if __name__ == "__main__":
    main()
