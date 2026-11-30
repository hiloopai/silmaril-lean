#!/usr/bin/env python3
"""Probe the ListArgv profile and its documented boundaries on pinned Redis."""

import json
import tomllib

from check import C1, check_redis


def bulk(raw):
    return {"bulk": list(raw)}


def error(message):
    return {"error": message}


def probes():
    key, dest, token_key = b"\0\xff", b"", b"RIGHT"
    value, padded, missing = b"\0\r\n\xff", b"01", b"missing"
    max_long, min_long = b"9223372036854775807", b"-9223372036854775808"
    syntax = error("ERR syntax error")
    integer = error("ERR value is not an integer or out of range")
    magnitude = error(
        "ERR value is out of range, value must between -9223372036854775807 and 9223372036854775807"
    )
    multi_count = error("ERR count should be greater than 0")
    numkeys = error("ERR numkeys should be greater than 0")
    null_array = {"nullArray": True}
    state, cases = {}, []

    def check(argv, reply, **changes):
        for name, items in changes.items():
            state[{"src": key, "dst": dest}[name]] = {"list": [list(item) for item in items]} if items else None
        cases.append({"argv": argv, "reply": reply, "store": [
            {"key": list(k), "value": state.get(k)} for k in (key, dest, token_key, missing)
        ]})

    check((b"lPuSh", key, value), 1, src=[value])
    check((b"rPuSh", key, padded, value, b""), 4, src=[value, padded, value, b""])
    check((b"LLEN", key), 4)
    check((b"LINDEX", key, b"-4"), bulk(value))
    check((b"LINDEX", key, min_long), None)
    check((b"LRANGE", key, min_long, max_long), list(map(bulk, [value, padded, value, b""])))
    for word in (b"", b"-0", b"+1", b"01", b"-01", b" 1", b"1 ", b"1.0", b"1e0",
                 b"\xd9\xa1", b"1\0", b"9223372036854775808", b"-9223372036854775809",
                 b"999999999999999999999"):
        check((b"LINDEX", key, word), integer)

    check((b"LSET", key, b"oops", value), integer)
    check((b"LSET", key, b"-1", value), "OK", src=[value, padded, value, value])
    check((b"LINSERT", key, b"bEfOrE", padded, b""), 5, src=[value, b"", padded, value, value])
    check((b"LINSERT", key, b"beside", padded, b""), syntax)
    check((b"LPOS", key, value, b"COUNT", b"1", b"rAnK", b"-1", b"COUNT", b"0", b"MAXLEN", b"2"), [4, 3])
    check((b"LPOS", key, value, b"RANK", b"0", b"junk"), error(
        "ERR RANK can't be zero: use 1 to start from the first match, "
        "2 from the second ... or use negative to start from the end of the list"))
    check((b"LPOS", key, value, b"RANK", min_long, b"rank", b"1"), magnitude)
    check((b"LPOS", key, value, b"COUNT", b"00", b"junk"), error("ERR COUNT can't be negative"))
    check((b"LPOS", key, value, b"MAXLEN", b"-1"), error("ERR MAXLEN can't be negative"))
    check((b"LPOS", key, value, b"MAXLEN"), syntax)
    check((b"LREM", key, min_long, value), magnitude)
    check((b"LREM", key, b"-1", value), 1, src=[value, b"", padded, value])
    check((b"LTRIM", missing, b"bad", b"0"), integer)
    check((b"LTRIM", key, b"1", b"-1"), "OK", src=[b"", padded, value])
    check((b"lpushx", key, value, b""), 5, src=[b"", value, b"", padded, value])
    check((b"rpushx", key, b""), 6, src=[b"", value, b"", padded, value, b""])
    check((b"LPOP", key, b"0"), [])
    check((b"LPOP", key), bulk(b""), src=[value, b"", padded, value, b""])
    check((b"LPOP", key, b"bad", b"extra"), error("ERR wrong number of arguments for 'lpop' command"))
    check((b"RPOP", key, b"-1"), error("ERR value is out of range, must be positive"))
    check((b"RPOP", key, b"+1"), error("ERR value is out of range, must be positive"))
    check((b"RPOP", key), bulk(b""), src=[value, b"", padded, value])
    check((b"RPOP", key, b"1"), [bulk(value)], src=[value, b"", padded])
    check((b"LMOVE", key, dest, b"RIGHT", b"lEfT"), bulk(padded), src=[value, b""], dst=[padded])
    check((b"RPOPLPUSH", dest, key), bulk(padded), src=[padded, value, b""], dst=[])

    check((b"LMPOP", b"bad", key), error("ERR wrong number of arguments for 'lmpop' command"))
    check((b"LMPOP", b"bad", key, b"LEFT"), numkeys)
    check((b"LMPOP", b"0", key, b"LEFT"), numkeys)
    check((b"LMPOP", b"3", key, b"LEFT"), syntax)
    check((b"LMPOP", b"1", key, b"bad", b"COUNT", b"bad"), syntax)
    check((b"LMPOP", b"1", key, b"RIGHT", b"COUNT", b"0", b"junk"), multi_count)
    check((b"LMPOP", b"1", key, b"RIGHT", b"COUNT", b"1", b"COUNT", b"2"), syntax)
    check((b"LMPOP", b"2", token_key, key, b"lEfT", b"cOuNt", b"2"),
          [bulk(key), [bulk(padded), bulk(value)]], src=[b""])
    check((b"LMPOP", b"1", missing, b"RIGHT"), null_array)

    check((b"LMOVEM", key, dest, b"LEFT", b"RIGHT", b"COUNT", b"bad"), syntax)
    check((b"LMOVEM", key, dest, b"LEFT", b"RIGHT", b"COUNT", b"bad", b"JUNK"), multi_count)
    check((b"LMOVEM", key, dest, b"LEFT", b"RIGHT", b"WRONG", b"bad", b"OBO"), syntax)
    check((b"LMOVEM", key, dest, b"LEFT", b"RIGHT", b"COUNT", b"1", b"JUNK"), syntax)
    check((b"LMOVEM", key, dest, b"LEFT", b"RIGHT"), [bulk(b"")], src=[], dst=[b""])
    check((b"LMOVEM", dest, key, b"LEFT", b"RIGHT", b"EXACTLY", b"2", b"oBo"), null_array)
    check((b"LMOVEM", dest, key, b"LEFT", b"RIGHT", b"cOuNt", max_long, b"BULK"),
          [bulk(b"")], src=[b""], dst=[])

    # These three replies establish the documented exclusions from decoder error parity.
    check((b"LINDEX", missing, b"bad"), None)
    check((b"LSET", missing, b"+1", value), error("ERR no such key"))
    check((b"LPOS", key, b"", b"COUNT\0suffix", b"0"), [0])
    return cases


def main():
    shard = tomllib.loads((C1 / "experimental/list-argv-coverage.toml").read_text())
    reference = json.loads((C1 / shard["reference"]).read_text())
    inventory = json.loads((C1 / shard["inventory"]).read_text())
    names = {row["name"] for row in inventory["commands"]
             if row["family"] == "list" and "standalone-core" in row["profiles"]
             and "blocking" not in row["flags"]}
    cases = probes()
    observed = {case["argv"][0].decode("ascii").lower() for case in cases}
    assert reference["server"]["commit"] == shard["server_commit"] == inventory["server_commit"]
    assert reference["release"] == shard["release"] == inventory["release"]
    assert names == observed == set(shard["forms"])
    for limit in shard["empirical"]["list_max_listpack_size"]:
        print(f"list-max-listpack-size {limit}", flush=True)
        check_redis(cases, reference, "--list-max-listpack-size", str(limit))


if __name__ == "__main__":
    main()
