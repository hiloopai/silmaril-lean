#!/usr/bin/env bash
# Offline checks of storeld-preflight on the proved Phase 3a fixtures and the Phase 4c
# admission fixtures. Needs no network, no upstream loader and no write access to /nix/store.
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

# Phase 4c admission: the stores and certs of Admission.ExampleDefs (Cli.Example proves each
# verdict). Accepted cases dispatch exactly wrapperArgs; refused ones name the plane, exit 126
# and never start the loader.
adm=$fx/admission
[ -f "$adm/manifest" ] || fail "--dump-fixtures wrote no admission fixtures"
for f in kairos.store kairos.cert kairos-coalesced.store kairos-coalesced.cert kairos-retired.store \
  chronos.store chronos.cert chronos-revoked.store chronos-pruned.store; do
  [ -s "$adm/$f" ] || fail "missing admission fixture $f"
done
fixture_now=$(awk '$1 == "now" { print $2 }' "$adm/manifest")
# planes KSTORE KCERT CSTORE CCERT: the admission flags, in $planes.
planes() { planes=(--kairos-store "$1" --kairos-cert "$2" --chronos-store "$3" --chronos-cert "$4"); }
live() { planes "$adm/kairos.store" "$adm/kairos.cert" "$adm/chronos.store" "$adm/chronos.cert"; }
# refused NAME CODE REASON ARGS...: check-only and dispatch both refuse, and the loader never runs.
refused() {
  local name=$1 code=$2 reason=$3
  shift 3
  expect "$code" "$name, check-only" "$bin" --check-only --loader "$sentinel" --root-sha256 "$pin" \
    --fs-root "$fx/ok" "$@" -- "$root"
  grep_err "$reason"
  expect "$code" "$name, dispatch" "$bin" --root-sha256 "$pin" --fs-root "$fx/ok" \
    --unsafe-fs-root-dispatch --loader "$sentinel" "$@" -- "$root" a b
  grep_err "$reason"
  never_ran "$name"
}
cases=0
while read -r _ name ks kc cs cc now code thm reason; do
  planes "$adm/$ks" "$adm/$kc" "$adm/$cs" "$adm/$cc"
  if [ "$code" = 0 ]; then
    expect 0 "admission $name, check-only ($thm)" "$bin" --check-only --loader "$sentinel" \
      --root-sha256 "$pin" --fs-root "$fx/ok" "${planes[@]}" --now "$now" -- "$root"
    grep_out "OK 3 store paths, root sha256:$pin, admitted: kairos epoch 3, chronos [1000, 2000) at $now"
    never_ran "admission $name, check-only"
    rm -f "$tmp/argv"
    expect 0 "admission $name, dispatch" "$bin" --root-sha256 "$pin" --fs-root "$fx/ok" \
      --unsafe-fs-root-dispatch --loader "$recorder" "${planes[@]}" --now "$now" -- "$root" a1 a2
    printf '%s\n' --verify -- "$root" a1 a2 | cmp -s - "$tmp/argv" || fail "argv $(cat "$tmp/argv")"
  else
    refused "admission $name ($thm)" "$code" "REFUSED ($code): $reason" "${planes[@]}" --now "$now"
  fi
  cases=$((cases + 1))
done < <(grep '^case ' "$adm/manifest")
[ "$cases" = 9 ] || fail "expected 9 admission cases, ran $cases"

# Admission without a pin, and with a loader status passed through.
live
expect 0 "admission, unpinned" "$bin" --check-only --fs-root "$fx/ok" "${planes[@]}" \
  --now "$fixture_now" "$root"
expect 7 "admission returns loader status 7" env FAKE_STATUS=7 "$bin" --fs-root "$fx/ok" \
  --unsafe-fs-root-dispatch --loader "$recorder" "${planes[@]}" --now "$fixture_now" -- "$root"
printf '%s\n' --verify -- "$root" | cmp -s - "$tmp/argv" || fail "argv $(cat "$tmp/argv")"

# Boundaries of the clock: the landmark's issue time and the last second of its age.
expect 0 "admission at the landmark's issuedAt" "$bin" --check-only --fs-root "$fx/ok" \
  "${planes[@]}" --now 1100 "$root"
expect 0 "admission at issuedAt + maxLandmarkAge" "$bin" --check-only --fs-root "$fx/ok" \
  "${planes[@]}" --now 1700 "$root"
# Without --now the wall clock decides; the fixture expired at 2000.
refused "admission at the wall clock" 126 "REFUSED (126): chronos: expired" "${planes[@]}"

# flip FILE OFFSET: copy FILE to $tmp and flip the low bit of the byte at OFFSET.
flip() {
  local out=$tmp/$(basename "$1").flipped byte
  cp "$1" "$out"
  byte=$(od -An -tu1 -j "$2" -N1 "$out" | tr -d ' ')
  printf "\\$(printf %03o $((byte ^ 1)))" | dd of="$out" bs=1 seek="$2" conv=notrunc 2>/dev/null
  cmp -s "$1" "$out" && fail "flip $1 $2 changed nothing"
  echo "$out"
}
# A Kairos cert's sibling hashes start at 112 + 3 * 8, a Chronos cert's at 88 + 3 * 8.
planes "$adm/kairos.store" "$(flip "$adm/kairos.cert" 140)" "$adm/chronos.store" "$adm/chronos.cert"
refused "mutated Kairos sibling hash" 126 \
  "REFUSED (126): kairos: inclusion proof does not reach the landmark" "${planes[@]}" --now 1500
planes "$adm/kairos.store" "$adm/kairos.cert" "$adm/chronos.store" "$(flip "$adm/chronos.cert" 120)"
refused "mutated Chronos sibling hash" 126 \
  "REFUSED (126): chronos: inclusion proof does not reach the landmark" "${planes[@]}" --now 1500
# A flipped root digest in the leaf: the entry is no longer in the log under the landmark.
planes "$adm/kairos.store" "$(flip "$adm/kairos.cert" 8)" "$adm/chronos.store" "$adm/chronos.cert"
refused "mutated Kairos leaf root" 126 "REFUSED (126): kairos: inclusion proof" "${planes[@]}" --now 1500
# A flipped landmark root in a trust store.
planes "$adm/kairos.store" "$adm/kairos.cert" "$(flip "$adm/chronos.store" 64)" "$adm/chronos.cert"
refused "mutated Chronos landmark root" 126 "REFUSED (126): chronos: inclusion proof" \
  "${planes[@]}" --now 1500

# Cross-plane and cross-kind swaps fail to decode, before the closure is read.
planes "$adm/kairos.store" "$adm/chronos.cert" "$adm/chronos.store" "$adm/kairos.cert"
refused "certs swapped across planes" 126 \
  "REFUSED (126): kairos: $adm/chronos.cert is not a canonical kairos cert (it is a Chronos cert)" \
  "${planes[@]}" --now 1500
planes "$adm/kairos.store" "$adm/kairos.cert" "$adm/chronos.store" "$adm/kairos.cert"
refused "Kairos cert as the Chronos cert" 126 \
  "REFUSED (126): chronos: $adm/kairos.cert is not a canonical chronos cert (it is a Kairos cert)" \
  "${planes[@]}" --now 1500
planes "$adm/chronos.store" "$adm/kairos.cert" "$adm/kairos.store" "$adm/chronos.cert"
refused "stores swapped across planes" 126 "(it is a Chronos trust store)" "${planes[@]}" --now 1500
planes "$adm/kairos.cert" "$adm/kairos.store" "$adm/chronos.store" "$adm/chronos.cert"
refused "Kairos cert and store swapped" 126 "(it is a Kairos cert)" "${planes[@]}" --now 1500

# Strict decoding: a trailing byte, a truncated file, an empty file.
cp "$adm/chronos.store" "$tmp/trailing.store" && printf '\0' >>"$tmp/trailing.store"
planes "$adm/kairos.store" "$adm/kairos.cert" "$tmp/trailing.store" "$adm/chronos.cert"
refused "trailing byte in a store" 126 "is not a canonical chronos trust store" "${planes[@]}" --now 1500
head -c 150 "$adm/kairos.cert" >"$tmp/short.cert"
planes "$adm/kairos.store" "$tmp/short.cert" "$adm/chronos.store" "$adm/chronos.cert"
refused "truncated cert" 126 "is not a canonical kairos cert" "${planes[@]}" --now 1500
: >"$tmp/empty.store"
planes "$tmp/empty.store" "$adm/kairos.cert" "$adm/chronos.store" "$adm/chronos.cert"
refused "empty store" 126 "is not a canonical kairos trust store" "${planes[@]}" --now 1500
planes "$adm/kairos.store" "$adm/kairos.cert" "$tmp/absent.store" "$adm/chronos.cert"
refused "unreadable admission file" 126 "REFUSED (126): chronos: cannot read trust store" \
  "${planes[@]}" --now 1500

# The preflight still runs first, and its refusals keep their exit codes.
live
expect 127 "admission, missing dependency" "$bin" --check-only --fs-root "$fx/missing-dep" \
  "${planes[@]}" --now 1500 "$root"
grep_err "REFUSED (127): preflight: missing store path /nix/store/"
expect 126 "admission, tampered dependency" "$bin" --fs-root "$fx/tampered-byte" \
  --unsafe-fs-root-dispatch --loader "$sentinel" "${planes[@]}" --now 1500 -- "$root"
grep_err "REFUSED (126): preflight: SHA-256 mismatch"
never_ran "admission, tampered dependency"
expect 126 "admission, wrong root pin" "$bin" --root-sha256 "$other" --fs-root "$fx/ok" \
  --unsafe-fs-root-dispatch --loader "$sentinel" "${planes[@]}" --now 1500 -- "$root"
grep_err "REFUSED (126): preflight: SHA-256 mismatch for $root"
never_ran "admission, wrong root pin"

# Partial admission flags are usage errors, before any file is read.
k=(--kairos-store "$adm/kairos.store" --kairos-cert "$adm/kairos.cert")
c=(--chronos-store "$adm/chronos.store" --chronos-cert "$adm/chronos.cert")
for partial in "k" "c" "now" "k3" "c3"; do
  case $partial in
    k) args=("${k[@]}") ;;
    c) args=("${c[@]}" --now 1500) ;;
    now) args=(--now 1500) ;;
    k3) args=("${k[@]}" --chronos-store "$adm/chronos.store") ;;
    c3) args=(--kairos-cert "$adm/kairos.cert" "${c[@]}") ;;
  esac
  expect 2 "partial admission flags ($partial)" "$bin" --fs-root "$fx/ok" --unsafe-fs-root-dispatch \
    --loader "$sentinel" "${args[@]}" -- "$root"
  never_ran "partial admission flags ($partial)"
done
grep_err "admission needs all of --kairos-store, --kairos-cert, --chronos-store and --chronos-cert"
expect 2 "--now without admission files" "$bin" --check-only --fs-root "$fx/ok" --now 1500 "$root"
grep_err "--now needs the admission files"
live
expect 2 "--now not a number" "$bin" --check-only --fs-root "$fx/ok" "${planes[@]}" --now 15e2 "$root"
expect 2 "--now beyond uint64" "$bin" --check-only --fs-root "$fx/ok" "${planes[@]}" \
  --now 18446744073709551616 "$root"
expect 2 "--kairos-store without a file" "$bin" --check-only --kairos-store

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
