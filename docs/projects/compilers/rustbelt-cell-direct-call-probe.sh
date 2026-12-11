#!/usr/bin/env bash
set -euo pipefail

temp=$(mktemp -d)
trap 'rm -rf "$temp"' EXIT
compiler=(rustc +1.85.0 --edition=2024 --crate-name cell_direct_call_probe --crate-type lib)
version=$("${compiler[@]}" --version --verbose)
grep -Fxq 'commit-hash: 4d91de4e48198da2e33413efdcd9cd2cc0c46688' <<< "$version"
printf '%s\n' "$version"

probe() {
  local label=$1 entry=$2 expected_metadata=$3 stage status
  printf '\n%s | %s\n' "$label" "$entry"
  printf '%s\n' 'use std::cell::Cell;' 'fn peek(c: &Cell<i32>) -> i32 { c.get() }' "$entry" > "$temp/probe.rs"
  for stage in parse early metadata; do
    status=0
    case "$stage" in
      parse) RUSTC_BOOTSTRAP=1 "${compiler[@]}" -Z parse-crate-root-only "$temp/probe.rs" > "$temp/log" 2>&1 || status=$?;;
      early) RUSTC_BOOTSTRAP=1 "${compiler[@]}" -Z no-analysis "$temp/probe.rs" > "$temp/log" 2>&1 || status=$?;;
      metadata) "${compiler[@]}" --emit=metadata "$temp/probe.rs" -o "$temp/probe.rmeta" > "$temp/log" 2>&1 || status=$?;;
    esac
    printf '  %-8s %s\n' "$stage" "$status"
    if [[ "$stage" = metadata && -n "$expected_metadata" ]]; then
      [[ $status = 1 ]] && grep -F "error[$expected_metadata]" "$temp/log" || { cat "$temp/log" >&2; return 1; }
    elif [[ $status != 0 ]]; then
      cat "$temp/log" >&2
      return 1
    fi
  done
}

probe raw_get 'pub fn entry(c: &Cell<i32>) { r#peek(c); }' ''
probe raw_get_wrong_sort 'pub fn entry(c: &i32) { r#peek(c); }' E0308
