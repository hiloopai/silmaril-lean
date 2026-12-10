#!/usr/bin/env bash
set -euo pipefail
temp=$(mktemp -d); trap 'rm -rf "$temp"' EXIT
compiler=(rustc +1.85.0 --edition=2024 --crate-name range_probe --crate-type lib -A unused_variables -A dead_code)
version=$("${compiler[@]}" --version --verbose)
[[ $version == *'commit-hash: 4d91de4e48198da2e33413efdcd9cd2cc0c46688'* ]]
printf '%s\n' "$version"
probe() {
 local label=$1 source=$2 expected=$3 stage status results=()
 printf '\n%s | %s\n' "$label" "$source"
 printf '%s\n' "$source" >"$temp/probe.rs"
 for stage in parse early metadata; do
  status=0
  case "$stage" in
   parse) RUSTC_BOOTSTRAP=1 "${compiler[@]}" -Z parse-crate-root-only "$temp/probe.rs" >"$temp/log" 2>&1 || status=$?;;
   early) RUSTC_BOOTSTRAP=1 "${compiler[@]}" -Z no-analysis "$temp/probe.rs" >"$temp/log" 2>&1 || status=$?;;
   metadata) "${compiler[@]}" --emit=metadata "$temp/probe.rs" -o "$temp/probe.rmeta" >"$temp/log" 2>&1 || status=$?;;
  esac
  results+=("$status"); printf '  %-8s %s\n' "$stage" "$status"
  awk '/^error/ && ++n <= 3 { print }' "$temp/log"
 done
 [[ "${results[*]}" == "$expected" ]]
}
probe inclusive_valid 'fn main(){ let _ = 1..=2; }' '0 0 0'
probe exclusive_valid 'fn main(){ let _ = 1..2; }' '0 0 0'
probe open_start 'fn main(){ let _ = ..2; }' '0 0 0'
probe open_end 'fn main(){ let _ = 1..; }' '0 0 0'
probe full_open 'fn main(){ let _ = ..; }' '0 0 0'
probe arithmetic_precedence 'fn main(){ let _: std::ops::RangeInclusive<i32> = 1 + 2..=3 * 4; }' '0 0 0'
probe assignment_precedence 'fn main(){ let mut r = 0..1; let _: () = r = 2..3; }' '0 0 0'
probe chained 'fn main(){ let _ = 1..2..3; }' '1 1 1'
probe inclusive_missing_end 'fn main(){ let _ = 1..=; }' '1 1 1'
probe split_dots 'fn main(){ let _ = 1. .2; }' '0 0 1'
probe split_dot_eq 'fn main(){ let _ = 1. .=2; }' '1 1 1'
probe joint_dot_run 'fn main(){ let _ = 1....2; }' '1 1 1'
probe extra_equals 'fn main(){ let _ = 1..==2; }' '1 1 1'
probe ellipsis_expr 'fn main(){ let _ = 1...2; }' '1 1 1'
probe ellipsis_macro 'macro_rules! m { ($($x:ident)...+) => {} }' '0 0 0'
probe dots_macro 'macro_rules! m { ($($x:ident)..=+) => {} }' '0 0 0'
probe array_range 'fn main(){ let _ = [1..=2]; }' '0 0 0'
probe index_range 'fn main(){ let _ = [1,2][1..=2]; }' '0 0 0'
probe pattern_range 'fn main(){ let 1..=2 = 1; }' '0 0 1'
probe precedence_paren 'fn main(){ let _ = ((1..=2), 3); }' '0 0 0'
probe bound_assoc 'fn main(){ let _ = (1..=2)..=3; }' '0 0 1'
probe bound_assoc2 'fn main(){ let _ = 1..=(2..=3); }' '0 0 1'
