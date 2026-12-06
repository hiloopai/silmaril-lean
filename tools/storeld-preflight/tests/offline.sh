#!/usr/bin/env bash
# Offline checks of storeld-preflight on the proved Phase 3a fixtures. Needs no network,
# no upstream loader and no write access to /nix/store.
#
#   lake build storeld-preflight
#   tools/storeld-preflight/tests/offline.sh .lake/build/bin/storeld-preflight
set -euo pipefail
bin=$(cd "$(dirname "${1:?usage: offline.sh PATH/TO/storeld-preflight}")" && pwd)/$(basename "$1")
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
fail() { echo "offline.sh: FAIL: $*" >&2; exit 1; }
pass() { echo "ok - $*"; }

# expect CODE NAME CMD...: run CMD, require exit CODE, keep stdout/stderr in $tmp/out, $tmp/err.
expect() {
  local want=$1 name=$2 got=0
  shift 2
  "$@" </dev/null >"$tmp/out" 2>"$tmp/err" || got=$?
  [ "$got" = "$want" ] || { cat "$tmp/out" "$tmp/err" >&2; fail "$name: exit $got, expected $want"; }
  pass "$name (exit $got)"
}
grep_err() { grep -qF -- "$1" "$tmp/err" || { cat "$tmp/err" >&2; fail "stderr lacks '$1'"; }; }
grep_out() { grep -qF -- "$1" "$tmp/out" || { cat "$tmp/out" >&2; fail "stdout lacks '$1'"; }; }

fx=$tmp/fixtures
expect 0 "dump the proved fixtures" "$bin" --dump-fixtures "$fx"
root=$(awk '$1 == "root" { print $2 }' "$fx/manifest")
pin=$(awk '$1 == "root-sha256" { print $2 }' "$fx/manifest")
[ "$pin" = 71d2fc7bb236cbe4426c1e62988ede71ff8c2f2f0f5bed2b16bf5b8eea560915 ] || fail "root digest $pin"
[ "$(sha256sum <"$fx/ok$root" | cut -d' ' -f1)" = "$pin" ] || fail "dumped root bytes do not hash to the pin"

# A loader that must never run, and one that records its argv and environment.
sentinel=$tmp/sentinel-loader
cat >"$sentinel" <<EOF
#!/bin/sh
touch "$tmp/sentinel-ran"
exit 99
EOF
recorder=$tmp/recording-loader
cat >"$recorder" <<EOF
#!/bin/sh
printf '%s\n' "\$@" >"$tmp/argv"
printf '%s\n' "\${STORELD_STATS:-unset}" >"$tmp/stats"
exit "\${FAKE_STATUS:-0}"
EOF
chmod +x "$sentinel" "$recorder"
never_ran() { [ ! -e "$tmp/sentinel-ran" ] || fail "$1 started the loader"; }

# The accepted fixture.
expect 0 "ok fixture, pinned" "$bin" --check-only --fs-root "$fx/ok" --root-sha256 "$pin" -- "$root"
grep_out "OK 3 store paths, root sha256:$pin"
expect 0 "ok fixture, unpinned, --stats" "$bin" --check-only --stats --fs-root "$fx/ok" "$root"
[ "$(grep -c '/nix/store/' "$tmp/out")" = 3 ] || fail "--stats lists three store paths"

# The four proved rejections, in check-only mode and with a loader that must not start.
while read -r _ name pinned code _; do
  flags=()
  [ "$pinned" = pinned ] && flags=(--root-sha256 "$pin")
  expect "$code" "$name, check-only" "$bin" --check-only "${flags[@]}" --fs-root "$fx/$name" -- "$root"
  grep_err REFUSED
  expect "$code" "$name, dispatch" "$bin" "${flags[@]}" --fs-root "$fx/$name" \
    --unsafe-fs-root-dispatch --loader "$sentinel" -- "$root" a b
  never_ran "$name"
done < <(grep '^case ' "$fx/manifest" | grep -v '^case ok ')
expect 127 "missing-dep diagnostic" "$bin" --check-only --fs-root "$fx/missing-dep" "$root"
grep_err "missing store path /nix/store/"
expect 126 "tampered-byte diagnostic" "$bin" --check-only --fs-root "$fx/tampered-byte" "$root"
grep_err "SHA-256 mismatch for /nix/store/"
grep_err "silmaril-storeld-leaf"
expect 126 "malformed-entry diagnostic" "$bin" --check-only --fs-root "$fx/malformed-entry" "$root"
grep_err "outside the admitted STORELD1 format profile"

# A wrong root pin is refused before dispatch.
other=$(printf '%064d' 0)
expect 126 "wrong root pin" "$bin" --root-sha256 "$other" --fs-root "$fx/ok" \
  --unsafe-fs-root-dispatch --loader "$sentinel" -- "$root"
grep_err "SHA-256 mismatch for $root"
never_ran "wrong root pin"

# Dispatch: the loader receives exactly Upstream.wrapperArgs and its status is returned.
for status in 0 7 126 127 200; do
  expect "$status" "dispatch returns loader status $status" env FAKE_STATUS="$status" "$bin" \
    --root-sha256 "$pin" --fs-root "$fx/ok" --unsafe-fs-root-dispatch --loader "$recorder" \
    -- "$root" arg1 arg2
  printf '%s\n' --verify -- "$root" arg1 arg2 | cmp -s - "$tmp/argv" || fail "argv $(cat "$tmp/argv")"
done
[ "$(cat "$tmp/stats")" = unset ] || fail "STORELD_STATS set without --stats"

# Flags after ROOT belong to the application and stay after `--`.
expect 0 "application flags stay after --" "$bin" --fs-root "$fx/ok" --unsafe-fs-root-dispatch \
  --loader "$recorder" "$root" --stats --verify -- x
printf '%s\n' --verify -- "$root" --stats --verify -- x | cmp -s - "$tmp/argv" ||
  fail "argv $(cat "$tmp/argv")"

# --stats reaches the loader through STORELD_STATS=1. The argv stays wrapperArgs.
expect 0 "--stats sets STORELD_STATS" "$bin" --stats --fs-root "$fx/ok" --unsafe-fs-root-dispatch \
  --loader "$recorder" -- "$root"
printf '%s\n' --verify -- "$root" | cmp -s - "$tmp/argv" || fail "argv $(cat "$tmp/argv")"
[ "$(cat "$tmp/stats")" = 1 ] || fail "STORELD_STATS=$(cat "$tmp/stats")"
grep_err "storeld-preflight: OK 3 store paths"

# Without --loader the STORELD_RUN environment variable selects the loader.
expect 0 "STORELD_RUN selects the loader" env STORELD_RUN="$recorder" "$bin" --fs-root "$fx/ok" \
  --unsafe-fs-root-dispatch -- "$root" z
printf '%s\n' --verify -- "$root" z | cmp -s - "$tmp/argv" || fail "argv $(cat "$tmp/argv")"

# A loader killed by a signal reports 128 + signal. A missing loader is 127.
printf '#!/bin/sh\nkill -SEGV $$\n' >"$tmp/segv-loader"
chmod +x "$tmp/segv-loader"
expect 139 "loader killed by SIGSEGV" "$bin" --fs-root "$fx/ok" --unsafe-fs-root-dispatch \
  --loader "$tmp/segv-loader" -- "$root"
expect 127 "missing loader" "$bin" --fs-root "$fx/ok" --unsafe-fs-root-dispatch \
  --loader "$tmp/absent-loader" -- "$root"
grep_err "cannot find loader"
expect 127 "no storeld-run on PATH" env -u STORELD_RUN PATH="$tmp/empty" "$bin" --fs-root "$fx/ok" \
  --unsafe-fs-root-dispatch -- "$root"

# A flag-like ROOT after `--` is a path, not a flag.
expect 127 "flag-like root after --" "$bin" --fs-root "$fx/ok" --unsafe-fs-root-dispatch \
  --loader "$sentinel" -- --stats
grep_err "missing store path --stats"
never_ran "flag-like root"

# Snapshot reader: symlinks and directories are refused, missing roots are 127.
cp -R "$fx/ok" "$tmp/links"
leaf=$(cd "$fx/ok" && find . -name '*leaf' | sed 's/^\.//')
mv "$tmp/links$leaf" "$tmp/links$leaf.real"
ln -s "$tmp/links$leaf.real" "$tmp/links$leaf"
expect 126 "symlinked dependency" "$bin" --check-only --fs-root "$tmp/links" "$root"
grep_err "refusing symlink"
expect 126 "directory root" "$bin" --check-only --fs-root "$fx/ok" "$(dirname "$root")"
grep_err "refusing directory"
expect 127 "missing root" "$bin" --check-only --fs-root "$fx/ok" /nix/store/absent

# Usage errors.
expect 2 "no ROOT" "$bin" --check-only
expect 2 "unknown flag" "$bin" --frobnicate "$root"
expect 2 "short pin" "$bin" --check-only --root-sha256 abc "$root"
expect 2 "non-hex pin" "$bin" --check-only --root-sha256 "$(printf 'g%.0s' {1..64})" "$root"
expect 2 "--fs-root without --check-only" "$bin" --fs-root "$fx/ok" --loader "$sentinel" "$root"
never_ran "--fs-root without --check-only"
expect 2 "--dump-fixtures with ROOT" "$bin" --dump-fixtures "$tmp/x" "$root"
expect 0 "--help" "$bin" --help
grep_out "usage: storeld-preflight"

echo "offline.sh: all checks passed"
