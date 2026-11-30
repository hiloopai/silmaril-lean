#!/usr/bin/env bash
set -euo pipefail

here=$(dirname "$0")
read -r image platform release < <(python3 -c '
import json, sys
with open(sys.argv[1]) as source:
    ref = json.load(source)
print(ref["runtime"]["image"], ref["runtime"]["platform"], ref["release"])
' "$here/reference.json")

docker run --rm -i --network host --platform "$platform" --entrypoint sh "$image" -s -- "$release" <<'PROBE'
set -eu
release=$1
case "$(redis-server --version)" in
    *" v=$release "*) ;;
    *) echo "Unexpected redis-server version" >&2; exit 1 ;;
esac

dir=$(mktemp -d)
cd "$dir"
redis-server --port 0 --unixsocket "$dir/redis.sock" --databases 1 \
    --save "" --appendonly no --enable-debug-command local > server.log 2>&1 &
pid=$!
trap 'kill "$pid" 2>/dev/null || true; wait "$pid" || true' EXIT
redis() { redis-cli -s "$dir/redis.sock" -e --raw "$@"; }

for retry in $(seq 100); do
    [ "$(redis PING 2>/dev/null)" = PONG ] && break
    sleep 0.05
done
[ "$(redis PING)" = PONG ] || { cat server.log >&2; exit 1; }

expect() {
    wanted=$1
    shift
    if ! actual=$(redis "$@") || [ "$actual" != "$wanted" ]; then
        printf '%s expected [%s], got [%s]\n' "$*" "$wanted" "$actual" >&2
        exit 1
    fi
}
expect_error() {
    wanted=$1
    shift
    if actual=$(redis "$@" 2>&1) || [ "$actual" != "$wanted" ]; then
        printf '%s expected error [%s], got [%s]\n' "$*" "$wanted" "$actual" >&2
        exit 1
    fi
}

expect OK DEBUG SET-ACTIVE-EXPIRE 0
expect -2 PTTL k
expect 0 PERSIST k
expect OK SET k v
expect -1 PTTL k
expect 0 PERSIST k
expect 1 PEXPIRE k 60000
expect 1 PERSIST k
expect -1 PTTL k
expect 1 PEXPIRE k 0
expect -2 PTTL k
expect 0 PEXPIREAT k -1

# The outer execution unit gives every inner command the same snapshot.
expect '750
1
-2' EVAL '
    redis.call("SET", KEYS[1], "v")
    redis.call("PEXPIRE", KEYS[1], "750")
    local ttl = redis.call("PTTL", KEYS[1])
    local now = redis.call("PEXPIRETIME", KEYS[1]) - 750
    local removed = redis.call("PEXPIREAT", KEYS[1], string.format("%.0f", now))
    return {ttl, removed, redis.call("PTTL", KEYS[1])}
' 1 k

numeric='ERR value is not an integer or out of range'
for invalid in +1 -0 01 ' 1' '1 ' '' 9223372036854775808 -9223372036854775809; do
    expect_error "$numeric" PEXPIRE k "$invalid"
done
printf '1\000' | expect_error "$numeric" -x PEXPIREAT k
expect_error "ERR invalid expire time in 'pexpire' command" PEXPIRE k 9223372036854775807
expect OK SET k v
expect 1 PEXPIREAT k 9223372036854775807
expect 1 PEXPIRE k -9223372036854775808
expect -2 PTTL k

expect 1 LPUSH k a
expect 1 PEXPIRE k 60000
expect 2 LPUSH k b
expect b LPOP k
expect 1 PERSIST k
expect 1 PEXPIRE k 60000
expect a LPOP k
expect -2 PTTL k
expect 1 LPUSH k c
expect -1 PTTL k
expect 1 PEXPIRE k 60000
expect OK SET k v
expect 0 PERSIST k
expect 1 DEL k k

# With active expiry disabled, DBSIZE can still count a key past its deadline.
expect OK SET k v
expect 1 PEXPIRE k 1
sleep 0.05
expect 1 DBSIZE
expect OK SET other v
expect 1 DEL k other other k
expect 0 DBSIZE

# Re-enable sampling and poll DBSIZE without looking up the key.
expect OK SET k v
expect 1 PEXPIRE k 1
expect OK DEBUG SET-ACTIVE-EXPIRE 1
for retry in $(seq 100); do
    [ "$(redis DBSIZE)" = 0 ] && break
    sleep 0.05
done
expect 0 DBSIZE

# All setters parse options before the integer argument, even on a missing key.
nx_conflict='ERR NX and XX, GT or LT options at the same time are not compatible'
comparison_conflict='ERR GT and LT options at the same time are not compatible'
for setter in expire expireat pexpire pexpireat; do
    expect_error "ERR wrong number of arguments for '$setter' command" "$setter" missing
    expect_error 'ERR Unsupported option first' "$setter" missing bad NX XX first second
    expect_error "$nx_conflict" "$setter" missing bad GT LT NX XX
    expect_error "$comparison_conflict" "$setter" missing bad gT lT
    expect_error "$numeric" "$setter" missing bad XX GT XX
    expect 0 "$setter" missing 1 LT
done
for query in ttl pttl expiretime pexpiretime; do
    expect_error "ERR wrong number of arguments for '$query' command" "$query" missing NX
    expect -2 "$query" missing
done
expect OK SET k v
printf 'nX\000ignored' | expect 1 -x EXPIRE k 10
printf 'G\000T' | expect_error 'ERR Unsupported option G' -x PEXPIRE k bad
printf '\000NX' | expect_error 'ERR Unsupported option ' -x PEXPIREAT k bad
expect 1 DEL k

# Keep one command snapshot for exact rounding, strict comparisons and immediate deletion.
expect OK EVAL '
    local k = KEYS[1]
    local r = redis.call
    local function decimal(n) return string.format("%.0f", n) end

    r("SET", k, "v")
    for _, q in ipairs({"TTL", "PTTL", "EXPIRETIME", "PEXPIRETIME"}) do
        assert(r(q, k) == -1, q .. " persistent")
    end
    assert(r("PEXPIRE", k, "499") == 1)
    assert(r("PTTL", k) == 499 and r("TTL", k) == 0)
    local now = r("PEXPIRETIME", k) - 499
    assert(r("PEXPIRE", k, "500") == 1 and r("TTL", k) == 1)
    assert(r("PEXPIRE", k, "1499") == 1 and r("TTL", k) == 1)
    assert(r("PEXPIRE", k, "1500") == 1 and r("TTL", k) == 2)

    local future = math.floor(now / 1000) + 59
    assert(r("PEXPIREAT", k, decimal(future * 1000 + 499)) == 1)
    assert(r("EXPIRETIME", k) == future)
    assert(r("PEXPIREAT", k, decimal(future * 1000 + 500)) == 1)
    assert(r("EXPIRETIME", k) == future + 1)

    assert(r("PERSIST", k) == 1)
    assert(r("EXPIRE", k, "60", "NX", "nx") == 1)
    assert(r("EXPIRE", k, "70", "NX") == 0)
    assert(r("PEXPIRE", k, "60000", "XX", "GT", "xx") == 0)
    assert(r("PEXPIRE", k, "60000", "LT", "XX") == 0)
    assert(r("PEXPIRE", k, "61000", "GT", "XX") == 1)
    assert(r("EXPIREAT", k, decimal(future), "LT", "XX") == 1)
    assert(r("PEXPIREAT", k, decimal(future * 1000 + 1), "XX", "GT") == 1)
    assert(r("PEXPIRETIME", k) == future * 1000 + 1)
    assert(r("PEXPIREAT", k, decimal(now), "XX", "GT") == 0)
    assert(r("PEXPIREAT", k, decimal(now), "LT", "XX") == 1)
    assert(r("TTL", k) == -2)

    r("SET", k, "v")
    assert(r("EXPIRE", k, "1", "GT") == 0)
    assert(r("EXPIREAT", k, "-1", "XX", "LT") == 0)
    assert(r("EXPIRE", k, "0", "LT") == 1)
    assert(r("EXPIRETIME", k) == -2)
    return "OK"
' 1 k

# Signed multiplication and relative addition have separate bounds.
expect_error "ERR invalid expire time in 'expire' command" EXPIRE missing -9223372036854776 XX
expect_error "ERR invalid expire time in 'expire' command" EXPIRE missing 9223372036854775 GT
expect_error "ERR invalid expire time in 'expireat' command" EXPIREAT missing 9223372036854776 LT
expect_error "$numeric" EXPIREAT missing -9223372036854775809 NX
expect OK SET k v
expect 1 EXPIREAT k 9223372036854775 NX
expect 9223372036854775000 PEXPIRETIME k
expect 1 PEXPIREAT k 9223372036854775499 XX GT
expect 9223372036854775 EXPIRETIME k
expect 1 PEXPIREAT k 9223372036854775500 XX GT
expect 9223372036854776 EXPIRETIME k
expect 1 PEXPIREAT k 9223372036854775807 XX GT
expect 9223372036854775807 PEXPIRETIME k
expect 9223372036854776 EXPIRETIME k
expect 1 EXPIREAT k -9223372036854775 XX LT
expect -2 TTL k

# Validation errors precede cleanup of a retained expired entry.
expect OK DEBUG SET-ACTIVE-EXPIRE 0
expect OK SET k v
expect 1 PEXPIRE k 1
sleep 0.05
expect_error "$nx_conflict" EXPIRE k bad NX XX
expect_error "$numeric" EXPIREAT k 01 GT
expect_error "ERR invalid expire time in 'pexpire' command" PEXPIRE k 9223372036854775807 XX
expect 1 DBSIZE
expect 0 EXPIRE k 1 NX
expect 0 DBSIZE

echo "Redis $release lifetime probe passed."
PROBE
