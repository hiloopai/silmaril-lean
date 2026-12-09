#!/usr/bin/env python3
"""Probe bare and exact-trim explicit-ID XADD NOMKSTREAM on the pinned Redis image.

These checks are empirical and independent of Lean. Streams have no consumer groups.
The earlier exact-trim cases also exercise explicit KEEPREF and server-only parser forms.
"""

import json
import os
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory

from check import C1, Client, connect


MAX = 2**64 - 1
TOP = f"{MAX}-{MAX}"
RANGE = 2**63
WRONG_TYPE = {"error": "WRONGTYPE Operation against a key holding the wrong kind of value"}
INVALID = {"error": "ERR Invalid stream ID specified as stream command argument"}
ZERO = {"error": "ERR The ID specified in XADD must be greater than 0-0"}
EXHAUSTED = {"error": "ERR The stream has exhausted the last possible ID, unable to add more items"}
SMALLER = {"error": "ERR The ID specified in XADD is equal or smaller than the target stream top item"}
INTEGER = {"error": "ERR value is not an integer or out of range"}
NEGATIVE = {"error": "ERR The MAXLEN argument must be >= 0."}
ARITY = {"error": "ERR wrong number of arguments for 'xadd' command"}
SYNTAX = {"error": "ERR syntax error"}
BOTH = {"error": "ERR syntax error, MAXLEN and MINID options at the same time are not compatible"}
NULL = None


def b(value):
    return value if isinstance(value, bytes) else str(value).encode()


def bulk(text):
    return {"bulk": list(b(text))}


def text(reply):
    return bytes(reply["bulk"]).decode()


def state(client, key):
    """Key type, live entries with fields, and last-generated ID: the model's observation."""
    kind = client.request(b"TYPE", key)
    if kind != "stream":
        return kind, None, None
    entries = [(text(item[0]), [bytes(x["bulk"]) for x in item[1]])
               for item in client.request(b"XRANGE", key, b"-", b"+")]
    assert client.request(b"XLEN", key) == len(entries), key
    reply = client.request(b"XINFO", b"STREAM", key)
    fields = dict(zip((bytes(k["bulk"]).decode() for k in reply[0::2]), reply[1::2]))
    return kind, entries, text(fields["last-generated-id"])


# Option spellings: where NOMKSTREAM goes, the `=` marker, and an explicit KEEPREF.
SPELLINGS = [
    ("NOMKSTREAM", "TRIM"), ("NOMKSTREAM", "TRIM="), ("TRIM", "NOMKSTREAM"),
    ("TRIM=", "NOMKSTREAM"), ("KEEPREF", "NOMKSTREAM", "TRIM"), ("NOMKSTREAM", "TRIM", "KEEPREF"),
]


def argv(strategy, threshold, spelling, nomk=True):
    out = []
    for word in spelling:
        if word.startswith("TRIM"):
            out += [b(strategy), *([b"="] if word.endswith("=") else []), b(threshold)]
        elif word != "NOMKSTREAM" or nomk:
            out.append(b(word))
    return out


def xadd(client, key, strategy, threshold, id_, fields=(b"f", b"v"),
         spelling=SPELLINGS[0], nomk=True):
    return client.request(b"XADD", key, *argv(strategy, threshold, spelling, nomk), b(id_),
                          *fields)


def strategies():
    yield from (("MAXLEN", n) for n in (0, 1, 3, RANGE - 1))
    yield from (("MINID", c) for c in ("0-0", "1-2", "5-3", "5-4", TOP))


def missing(client):
    """A missing key replies null and stays missing, once the checks before lookup pass."""
    for spelling in SPELLINGS:
        for strategy, threshold in strategies():
            for id_ in ("5-3", "0-1", TOP):
                assert xadd(client, b"absent", strategy, threshold, id_,
                            spelling=spelling) == NULL, (spelling, strategy, threshold, id_)
                assert client.request(b"EXISTS", b"absent") == 0
    assert client.request(b"DBSIZE") == 0


def prelookup(client):
    """Typed checks before the lookup: MAXLEN range, then 0-0, whatever the key holds."""
    assert client.request(b"SET", b"str", b"{") == "OK"
    for value in range(1, 4):
        assert client.request(b"XADD", b"live", b(f"1-{value}"), b"f", b"v") == bulk(f"1-{value}")
    prior = {key: state(client, key) for key in (b"str", b"live")}
    for spelling in SPELLINGS:
        for key in (b"nothing", b"str", b"live"):
            for count in (RANGE, MAX):
                for id_ in ("0-0", "9-9"):
                    assert xadd(client, key, "MAXLEN", count, id_, spelling=spelling) == INTEGER
            for strategy, threshold in strategies():
                assert xadd(client, key, strategy, threshold, "0-0", spelling=spelling) == ZERO
    assert client.request(b"EXISTS", b"nothing") == 0
    assert {key: state(client, key) for key in prior} == prior


def lookup(client):
    """After the checks: WRONGTYPE, then exhausted, then not increasing, with no write."""
    assert client.request(b"SET", b"str2", b"{") == "OK"
    assert client.request(b"HSET", b"hash", b"f", b"v") == 1
    assert client.request(b"XADD", b"top", b(TOP), b"f", b"v") == bulk(TOP)
    for seq in range(1, 7):
        assert client.request(b"XADD", b"stale", b(f"1-{seq}"), b"f", b"v") == bulk(f"1-{seq}")
    assert client.request(b"XDEL", b"stale", b"1-5", b"1-6") == 2
    prior = {key: state(client, key) for key in (b"str2", b"hash", b"top", b"stale")}
    for spelling in SPELLINGS:
        for strategy, threshold in strategies():
            assert xadd(client, b"str2", strategy, threshold, "1-0", spelling=spelling) == WRONG_TYPE
            assert xadd(client, b"hash", strategy, threshold, TOP, spelling=spelling) == WRONG_TYPE
            assert xadd(client, b"top", strategy, threshold, "1-1", spelling=spelling) == EXHAUSTED
            for id_ in ("1-6", "1-5", "1-1"):
                assert xadd(client, b"stale", strategy, threshold, id_,
                            spelling=spelling) == SMALLER
    assert {key: state(client, key) for key in prior} == prior


def present(client):
    """On a present stream, NOMKSTREAM is the trimmed XADD without it, on twin keys."""
    count = 0
    for spelling in SPELLINGS:
        for strategy, threshold in strategies():
            count += 1
            one, two = b(f"one{count}"), b(f"two{count}")
            for key in (one, two):
                for seq in range(1, 6):
                    assert client.request(b"XADD", key, b(f"5-{seq}"), b"f", b"v") == bulk(f"5-{seq}")
                assert client.request(b"XDEL", key, b"5-2", b"5-5") == 2
            fields = (b"f", b"v", b"f", b"w", b"\x00", b"")
            got = xadd(client, one, strategy, threshold, "6-0", fields, spelling)
            assert got == bulk("6-0"), got
            assert xadd(client, two, strategy, threshold, "6-0", fields, spelling, nomk=False) == got
            assert state(client, one) == state(client, two), (strategy, threshold)
            assert state(client, one)[2] == "6-0"


def drained(client):
    """A full trim keeps the key and the appended ID; later XADD reads that ID."""
    for strategy, threshold in (("MAXLEN", 0), ("MINID", "8-0"), ("MINID", TOP)):
        key = b(f"drained-{strategy}-{threshold}")
        for seq in (1, 2):
            assert client.request(b"XADD", key, b(f"5-{seq}"), b"f", b"v") == bulk(f"5-{seq}")
        assert xadd(client, key, strategy, threshold, "7-7") == bulk("7-7")
        assert state(client, key) == ("stream", [], "7-7")
        assert client.request(b"EXISTS", key) == 1
        # Still present, so NOMKSTREAM appends; stale IDs are refused, also without a trim.
        assert xadd(client, key, "MINID", "0-0", "7-7") == SMALLER
        assert client.request(b"XADD", key, b"NOMKSTREAM", b"7-6", b"f", b"v") == SMALLER
        assert xadd(client, key, "MAXLEN", 1, "7-8") == bulk("7-8")
        assert state(client, key) == ("stream", [("7-8", [b"f", b"v"])], "7-8")
        assert client.request(b"XADD", key, b"NOMKSTREAM", b"7-*", b"f", b"v") == bulk("7-9")
        assert client.request(b"XADD", key, b"7-*", b"f", b"v") == bulk("7-10")
        assert xadd(client, key, "MAXLEN", 0, "8-0") == bulk("8-0")
        # After DEL the key is missing again and NOMKSTREAM replies null.
        assert client.request(b"DEL", key) == 1
        assert xadd(client, key, strategy, threshold, "9-0") == NULL
        assert client.request(b"EXISTS", key) == 0


def legacy(client):
    """NOMKSTREAM without a trim is unchanged, and MINID 0-0 matches it on twin keys."""
    assert client.request(b"XADD", b"plain", b"NOMKSTREAM", b"1-1", b"f", b"v") == NULL
    assert client.request(b"EXISTS", b"plain") == 0
    for key in (b"plain", b"zero"):
        assert client.request(b"XADD", key, b"1-1", b"f", b"v") == bulk("1-1")
    for id_ in ("1-2", "1-1", "2-0"):
        got = client.request(b"XADD", b"plain", b"NOMKSTREAM", b(id_), b"f", b"v")
        assert xadd(client, b"zero", "MINID", "0-0", id_) == got
        assert state(client, b"plain") == state(client, b"zero")


def parser(client):
    """Upstream argument decoding, option order and arity: recorded, not modeled."""
    assert client.request(b"SET", b"pstr", b"{") == "OK"
    assert client.request(b"XADD", b"plive", b"1-1", b"f", b"v") == bulk("1-1")
    keys = (b"pnothing", b"pstr", b"plive")
    prior = {key: state(client, key) for key in keys}
    for key in keys:
        for spelling in SPELLINGS:
            # MAXLEN tokens: negative in range, then non-integers and out of range.
            for token in ("-1", f"-{RANGE}"):
                assert xadd(client, key, "MAXLEN", token, "0-0", spelling=spelling) == NEGATIVE
            for token in ("abc", "1.5", "", " 1", f"-{RANGE + 1}", "1-1"):
                assert xadd(client, key, "MAXLEN", token, "0-0", spelling=spelling) == INTEGER
            # MINID tokens that do not decode to a strict ID.
            for token in ("-", "+", "*", "5-*", "abc", "-1", "5-1-1", str(2**64)):
                assert xadd(client, key, "MINID", token, "0-0", spelling=spelling) == INVALID
            # Malformed entry IDs: fails before the 0-0 check and the lookup.
            for id_ in ("bogus", "5-1-1", "-1", str(2**64), "-", "+"):
                assert xadd(client, key, "MAXLEN", 1, id_, spelling=spelling) == INVALID, id_
                assert xadd(client, key, "MINID", "0-0", id_, spelling=spelling) == INVALID, id_
        # Option combinations and positions.
        assert client.request(b"XADD", key, b"NOMKSTREAM", b"MAXLEN", b"1", b"MINID", b"0-0",
                              b"0-0", b"f", b"v") == BOTH
        assert client.request(b"XADD", key, b"MINID", b"0-0", b"NOMKSTREAM", b"MAXLEN", b"1",
                              b"0-0", b"f", b"v") == BOTH
        assert client.request(b"XADD", key, b"MAXLEN", b"=", b"0-0", b"f", b"v") == INTEGER
        # Arity follows the option and ID parse and precedes 0-0 and the lookup.
        assert client.request(b"XADD", key, b"NOMKSTREAM", b"MAXLEN", b"1", b"0-0") == ARITY
        assert client.request(b"XADD", key, b"NOMKSTREAM", b"MAXLEN", b"1", b"0-0", b"f") == ARITY
        # NOMKSTREAM after the ID is a field name, which leaves an odd field count.
        assert client.request(b"XADD", key, b"MAXLEN", b"1", b"0-0", b"NOMKSTREAM",
                              b"f", b"v") == ARITY
        # A malformed entry ID wins over a later bad option.
        assert client.request(b"XADD", key, b"bogus", b"MAXLEN", b"-1") == INVALID
        # Repeated and lower-case NOMKSTREAM; a second KEEPREF is not an option, so it is
        # read as the entry ID.
        assert client.request(b"XADD", key, b"nomkstream", b"NOMKSTREAM", b"MAXLEN", b"1",
                              b"0-0", b"f", b"v") == ZERO
        assert client.request(b"XADD", key, b"KEEPREF", b"KEEPREF", b"NOMKSTREAM", b"MAXLEN",
                              b"1", b"0-0", b"f", b"v") == INVALID
    assert {key: state(client, key) for key in keys} == prior
    # A count with a leading `+` or zeros is not a canonical integer and is refused, while
    # the canonical spelling of the same count is accepted.
    for token in ("+0", "00", "001", "-0"):
        assert client.request(b"XADD", b"plive", b"NOMKSTREAM", b"MAXLEN", b(token), b"2-0",
                              b"f", b"v") == INTEGER, token
    assert state(client, b"plive") == prior[b"plive"]
    assert client.request(b"XADD", b"plive", b"NOMKSTREAM", b"MAXLEN", b"0", b"2-0",
                          b"f", b"v") == bulk("2-0")
    assert state(client, b"plive") == ("stream", [], "2-0")
    assert client.request(b"XADD", b"plive", b"NOMKSTREAM", b"MAXLEN", b"1", b"3-0",
                          b"f", b"v") == bulk("3-0")
    assert state(client, b"plive") == ("stream", [("3-0", [b"f", b"v"])], "3-0")
    # An abbreviated `<ms>` MINID cutoff decodes as `<ms>-0`; an abbreviated entry ID too.
    assert client.request(b"XADD", b"plive", b"NOMKSTREAM", b"MINID", b"4", b"4",
                          b"f", b"v") == bulk("4-0")
    assert state(client, b"plive") == ("stream", [("4-0", [b"f", b"v"])], "4-0")
    assert client.request(b"XADD", b"pnothing", b"NOMKSTREAM", b"MINID", b"4", b"0",
                          b"f", b"v") == ZERO


def assert_null_bulk(client, key, options):
    # Read RESP2 lines directly to distinguish null bulk from null array in both contexts.
    command = b" ".join([b"XADD", key, *options, b"1-0", b"f", b"v"]) + b"\r\n"
    client.connection.sendall(command)
    assert client.input.readline() == b"$-1\r\n"
    client.connection.sendall(b"MULTI\r\n" + command + b"EXEC\r\n")
    assert client.read_reply() == "OK" and client.read_reply() == "QUEUED"
    assert client.input.readline() == b"*1\r\n"
    assert client.input.readline() == b"$-1\r\n"
    assert client.request(b"EXISTS", key) == 0


def bare(client):
    key, wrong = b"bare", b"bare-wrong"
    options = (b"nOmKsTrEaM",)
    assert_null_bulk(client, key, options)
    assert client.request(b"SET", wrong, b"value") == "OK"
    assert client.request(b"XADD", wrong, *options, b"bad") == ARITY
    assert client.request(b"XADD", wrong, *options, b"bad", b"f") == INVALID
    assert client.request(b"XADD", wrong, *options, b"0-0", b"f") == ARITY
    assert client.request(b"XADD", wrong, *options, b"0-0", b"f", b"v") == ZERO
    assert client.request(b"XADD", wrong, *options, b"1-0", b"f", b"v") == WRONG_TYPE
    assert client.request(b"GET", wrong) == bulk("value")
    assert client.request(b"XADD", key, b"1-0", b"f", b"v") == bulk("1-0")
    assert client.request(b"XDEL", key, b"1-0") == 1
    assert client.request(b"XADD", key, *options, b"1-0", b"f", b"v") == SMALLER
    assert state(client, key) == ("stream", [], "1-0")
    fields = (b"NOMKSTREAM", b"MAXLEN", b"MINID", b"LIMIT", b"=", b"~")
    assert client.request(b"XADD", key, *options, b"1-1", *fields) == bulk("1-1")
    assert state(client, key) == ("stream", [("1-1", list(fields))], "1-1")


def exact_order(client):
    fields = (b"NOMKSTREAM", b"MAXLEN", b"MINID", b"IDMP", b"=", b"~")
    for strategy, threshold in ((b"mAxLeN", b"1"), (b"mInId", b"2-0")):
        for marker in ((), (b"=",)):
            trim = (strategy, *marker, threshold)
            nomk = (b"nOmKsTrEaM",)
            key = b"order-" + strategy + (b"-eq" if marker else b"")
            assert_null_bulk(client, key, (*trim, *nomk))
            for suffix, options in ((b"-prefix", (*nomk, *trim)), (b"-post", (*trim, *nomk))):
                target = key + suffix
                assert client.request(b"XADD", target, b"1-0", b"f", b"v") == bulk("1-0")
                assert client.request(b"XADD", target, *options, b"0-0", b"f") == ARITY
                assert client.request(b"XADD", target, *options, b"0-0", b"f", b"v") == ZERO
                assert client.request(b"XADD", target, *options, b"2-0", *fields) == bulk("2-0")
                assert client.request(b"XADD", target, *options, b"2-0", *fields) == SMALLER
                assert state(client, target) == ("stream", [("2-0", list(fields))], "2-0")


def main():
    reference = json.loads((C1 / "reference.json").read_text())
    assert reference["release"] == "8.12.0"
    runtime = reference["runtime"]
    with TemporaryDirectory(prefix="redis-stream-xadd-nomkstream-") as directory:
        container = subprocess.check_output([
            "docker", "run", "--rm", "-d", "--network", "host", "--platform", runtime["platform"],
            "--entrypoint", "redis-server", "--user", f"{os.getuid()}:{os.getgid()}",
            "--mount", f"type=bind,src={directory},dst=/probe", runtime["image"],
            "--port", "0", "--unixsocket", "/probe/redis.sock", "--unixsocketperm", "700",
            "--save", "", "--appendonly", "no",
        ], text=True).strip()
        try:
            with connect(Path(directory) / "redis.sock") as connection:
                client = Client(connection)
                with client.input:
                    server = bytes(client.request(b"INFO", b"server")["bulk"]).splitlines()
                    assert {b"redis_version:8.12.0", b"redis_mode:standalone", b"arch_bits:64"} <= set(server)
                    for scenario in (missing, prelookup, lookup, present, drained, legacy, parser, bare, exact_order):
                        scenario(client)
                        print(f"Redis 8.12.0 XADD NOMKSTREAM probe passed: {scenario.__name__}",
                              flush=True)
        finally:
            subprocess.run(["docker", "rm", "-f", container], check=True, stdout=subprocess.DEVNULL)


if __name__ == "__main__":
    main()
