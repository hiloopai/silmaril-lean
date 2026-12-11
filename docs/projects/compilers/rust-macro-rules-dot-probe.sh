#!/usr/bin/env bash
# Reproduce the compound repetition separator cases in rust-macro-rules.md.
set -euo pipefail
temp=$(mktemp -d)
trap 'rm -rf "$temp"' EXIT
compiler=(rustc +1.85.0 --edition=2024 --crate-name macro_probe --crate-type lib -A unused_macros)
version=$("${compiler[@]}" --version --verbose)
[[ $version == *'commit-hash: 4d91de4e48198da2e33413efdcd9cd2cc0c46688'* ]]
printf '%s\n' "$version"
probe() {
    local label=$1 source=$2 expected=$3 stage status results=()
    printf '\n%s | %s\n' "$label" "$source"
    printf '%s\n' "$source" > "$temp/probe.rs"
    for stage in parse early metadata; do
        status=0
        case "$stage" in
            parse) RUSTC_BOOTSTRAP=1 "${compiler[@]}" -Z parse-crate-root-only "$temp/probe.rs" >"$temp/log" 2>&1 || status=$? ;;
            early) RUSTC_BOOTSTRAP=1 "${compiler[@]}" -Z no-analysis "$temp/probe.rs" >"$temp/log" 2>&1 || status=$? ;;
            metadata) "${compiler[@]}" --emit=metadata "$temp/probe.rs" -o "$temp/probe.rmeta" >"$temp/log" 2>&1 || status=$? ;;
        esac
        results+=("$status")
        printf '  %-8s %s\n' "$stage" "$status"
        sed -n '/^error\(\[[^]]*\]\)\?:/p' "$temp/log"
    done
    [[ "${results[*]}" == "$expected" ]] || { printf 'expected %s\n' "$expected" >&2; return 1; }
}
probe dots 'macro_rules! m { ([$($x:ident)...+]) => {($($x)..=*)} }' '0 0 0'
probe frontend_fixture 'macro_rules! m {([$($x:ident)...+ z] $($y:tt)..=*) => {($($x)..=* q) $($y).. +}}' '0 0 0'
probe reverse_dots 'macro_rules! m { ($($x:ident)..=+) => {$($x)...*} }' '0 0 0'
probe two_dots 'macro_rules! m { ($($x:ident)..+) => {$($x)..*} }' '0 0 0'
probe separate_quantifier 'macro_rules! m { ($($x:ident)... /*gap*/ +) => {} }' '0 0 0'
probe split_first_joint 'macro_rules! m { ($($x:ident). ..+) => {} }' '0 1 1'
probe split_second_joint 'macro_rules! m { ($($x:ident)../*gap*/.+) => {} }' '0 1 1'
probe split_range_eq 'macro_rules! m { ($($x:ident).. =+) => {} }' '0 1 1'
probe extra_dot 'macro_rules! m { ($($x:ident)....+) => {} }' '0 1 1'
probe extra_equals 'macro_rules! m { ($($x:ident)...=+) => {} }' '0 1 1'
probe adjacent_distinct_separators 'macro_rules! m { ($($x:ident)..=+=) => {} }' '0 1 1'
probe optional 'macro_rules! m { ($($x:ident)..=?) => {} }' '0 1 1'
probe follow_set 'macro_rules! m { ($($x:expr)...*) => {} }' '0 1 1'
probe shift_family 'macro_rules! m { ($($x:ident)<<=+) => {$($x)>>=*} }' '0 0 0'
