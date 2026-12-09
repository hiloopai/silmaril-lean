#!/usr/bin/env bash
set -euo pipefail
temp=$(mktemp -d)
trap 'rm -rf "$temp"' EXIT
compiler=(rustc +1.85.0 --edition=2024 --crate-name range_precedence_probe --crate-type lib -A unused_variables -A dead_code)
version=$("${compiler[@]}" --version --verbose)
[[ $version == *'commit-hash: 4d91de4e48198da2e33413efdcd9cd2cc0c46688'* ]]
printf '%s\n' "$version"
probe() {
 local label=$1 source=$2 expected=$3 metadata_error=${4-} stage status results=()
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
 if [[ -n $metadata_error ]]; then
  grep -Fq "error[$metadata_error]" "$temp/log"
 fi
}
probe borrow_binds_inside 'fn f(x: i32, y: i32) { let _: std::ops::Range<&i32> = &x..&y; }' '0 0 0'
probe mutable_borrow 'fn f(mut x: i32, mut y: i32) { let _: std::ops::Range<&mut i32> = &mut x..&mut y; }' '0 0 0'
probe borrow_grouped_range 'fn f() { let _: &std::ops::Range<i32> = &(1..2); }' '0 0 0'
probe mismatch_borrow 'fn f() { let _ = &1..2; }' '0 0 1'
probe raw_borrow 'fn f(x: i32, y: i32) { let _: std::ops::Range<*const i32> = &raw const x..&raw const y; }' '0 0 0'
probe raw_temporary 'fn f() { let _ = &raw const (1..2); }' '0 0 1'
probe deref_call 'fn p() -> &'"'"'static i32 { &1 } fn f() { let _: std::ops::Range<i32> = *p()..*p(); }' '0 0 0'
probe field_binds_inside 'struct S { n: i32 } fn f(s: S) { let _: std::ops::Range<&i32> = &s.n..&s.n; }' '0 0 0'
probe method_binds_inside 'fn f() { let _: std::ops::RangeInclusive<i32> = 1i32.abs()..=2i32.abs(); }' '0 0 0'
probe field_call 'struct S { p: fn() -> i32 } fn f(s: S) { let _: std::ops::Range<i32> = (s.p)()..(s.p)(); }' '0 0 0'
probe range_in_call 'fn take(_: std::ops::Range<i32>) {} fn f() { take(1..2); }' '0 0 0'
probe method_on_grouped_range 'fn f() { let _: usize = (1..2).count(); }' '0 0 0'
probe call_on_grouped_range 'fn f() { (1..2)(); }' '0 0 1'
probe endpoints_bind_inside 'fn f() { let _: std::ops::RangeInclusive<i32> = 1 + 2..=3 * 4; }' '0 0 0'
probe assignment_binds_outside 'fn f() { let mut x = 0..1; let _: () = x = 1..2; }' '0 0 0'
probe range_as_assignment_lhs 'fn f() { let _ = 1..2 = 3; }' '1 1 1'
probe grouped_nested_bound 'fn f() { let _ = (1..2)..3; }' '0 0 1'
probe grouped_nested_matching_types 'fn f() { let _: std::ops::Range<std::ops::Range<i32>> = (1..2)..(3..4); }' '0 0 0'
probe chain 'fn f() { let _ = 1..2..3; }' '1 1 1'
probe inclusive_missing_end 'fn f() { let _ = 1..=; }' '1 1 1'
probe split_dots 'fn f(x: i32, y: i32) { let _ = x. .y; }' '1 1 1'
probe ellipsis 'fn f() { let _ = 1...2; }' '1 1 1'
probe ellipsis_then_equal 'fn f() { let _ = 1...=2; }' '1 1 1'
probe adjacent_distinct_deref 'fn f(p: &i32) { let _: std::ops::RangeTo<i32> = ..*p; }' '0 0 0'

# Caller-selected range layer. The checks above also apply to its admitted tight endpoints.
probe leading_inclusive_deref 'fn p() -> &'"'"'static i32 { &1 } fn f() { let _: std::ops::RangeToInclusive<i32> = ..=*p(); }' '0 0 0'
probe open_end_borrow 'fn f(x: i32) { let _: std::ops::RangeFrom<&i32> = &x..; }' '0 0 0'
probe both_ends_open 'fn f() { let _: std::ops::RangeFull = ..; }' '0 0 0'
probe range_on_assignment_spine 'fn f() { let mut a = (); let mut b = 1..2; a = b = 3..4; }' '0 0 0'
probe range_before_comma 'fn f() { let _: (std::ops::Range<&i32>, i32) = (&1..&2, 3); }' '0 0 0'
probe nested_prefix_end 'fn f() { let _ = 1..=..2; }' '0 0 1'
probe split_inclusive_operator 'fn f(x: i32, y: i32) { let _ = x.. =y; }' '1 1 1'
probe joint_four_dots 'fn f() { let _ = 1....2; }' '1 1 1'
probe assignment_to_range_statement 'fn f() { 1..2 = 3; }' '1 1 1'

# Selected parenthesis composition and adjacent Rust contexts.
probe parenthesized_nested_both_ends 'fn f() { let _: std::ops::RangeInclusive<std::ops::Range<i32>> = (1..2)..=(3..4); }' '0 0 0'
probe repeated_parentheses 'fn f() { let _: std::ops::Range<i32> = ((1..2)); }' '0 0 0'
probe parenthesized_assignment_rhs 'fn f() { let mut r = 0..1; r = (1..2); }' '0 0 0'
probe parenthesized_inner_eof 'fn f() { let _ = (1..=)..2; }' '1 1 1'
probe parenthesized_inner_ellipsis 'fn f() { let _ = (1...2)..3; }' '1 1 1'
probe parenthesized_inner_chain 'fn f() { let _ = (1..2..3); }' '1 1 1'
probe parenthesized_outer_chain 'fn f() { let _ = (1..2)..(3..4)..(5..6); }' '1 1 1'
probe tuple_not_plain_parentheses 'fn f() { let _ = (1..2, 3)..(4..5, 6); }' '0 0 0'

# Selected call arguments, assignment and postfix precedence.
probe call_mixed_trailing 'fn g() -> i32 { 0 } fn f(_: i32, _: std::ops::Range<i32>, _: std::ops::RangeToInclusive<i32>, _: i32) {} fn t() { f(0, 1..2, (..=3), g(),); }' '0 0 0'
probe call_open_end_at_comma 'fn f(_: std::ops::RangeFrom<i32>, _: i32) {} fn t() { f(1.., 2); }' '0 0 0'
probe call_empty 'fn f() {} fn t() { f(); }' '0 0 0'
probe call_tight_range_endpoints 'fn f(_: std::ops::Range<i32>) -> i32 { 0 } fn t() { let _: std::ops::RangeInclusive<i32> = f(1..2)..=f(3..4); }' '0 0 0'
probe call_nested_bare_names 'fn g(_: std::ops::Range<i32>) -> i32 { 0 } fn f(_: i32) {} fn t() { f(g(1..2)); }' '0 0 0'
probe call_computed_callee 'fn f(_: std::ops::Range<i32>) {} fn t() { (f)(1..2); }' '0 0 0'
probe call_missing_comma 'fn f(_: i32, _: std::ops::Range<i32>) {} fn t() { f(0 1..2); }' '1 1 1'
probe call_missing_argument 'fn f(_: std::ops::Range<i32>) {} fn t() { f(1..2,,); }' '1 1 1'
probe call_comma_without_argument 'fn f() {} fn t() { f(,); }' '1 1 1'
probe call_inclusive_child_eof 'fn f(_: std::ops::RangeInclusive<i32>) {} fn t() { f(1..=); }' '1 1 1'
probe call_chain 'fn f(_: std::ops::Range<i32>) {} fn t() { f(1..2..3); }' '1 1 1'
probe call_ellipsis 'fn f(_: std::ops::Range<i32>) {} fn t() { f(1...2); }' '1 1 1'
probe call_mismatched_delimiter 'fn f(_: std::ops::Range<i32>) {} fn t() { f(1..2]; }' '1 1 1'
probe brackets_are_indexing 'fn f(_: std::ops::Range<i32>) {} fn t() { let _ = f[1..2]; }' '0 0 1'

# CellLowering handoff: parse/early acceptance alone says nothing about Cell
# admission or the type of an argument. Methods/qualified calls are Rust-valid controls.
cell_setup='use std::cell::Cell; fn put(c: &Cell<i32>, n: i32) { c.set(n) }'
probe cell_bare_call "$cell_setup fn t(c: &Cell<i32>, n: i32) { put(c, n,); }" '0 0 0'
probe cell_marked_wrong_sort "$cell_setup fn t(c: &Cell<i32>) { put(c, 1..2,); }" '0 0 1' E0308
probe cell_method_excluded "$cell_setup fn t(c: &Cell<i32>, n: i32) { c.set(n); }" '0 0 0'
probe cell_qualified_excluded "$cell_setup fn t(c: &Cell<i32>, n: i32) { <Cell<i32>>::set(c, n); }" '0 0 0'

# Explicit trait-qualified calls with marked range arguments.
qualified_setup='struct T; trait Tr { fn f(_: std::ops::Range<i32>) -> i32; } impl Tr for T { fn f(_: std::ops::Range<i32>) -> i32 { 0 } }'
probe qualified_range_argument "$qualified_setup fn t() { let _: i32 = <T as Tr>::f(1..2); }" '0 0 0'
probe qualified_tight_endpoint "$qualified_setup fn t() { let _: std::ops::RangeInclusive<i32> = <T as Tr>::f(1..2)..=4; }" '0 0 0'
probe qualified_trailing_comma "$qualified_setup fn t() { let _ = <T as Tr>::f((1..2),); }" '0 0 0'
probe qualified_unresolved_trait 'struct T; fn t() { let _ = <T as Missing>::f(1..2); }' '0 1 1'
probe qualified_split_colons "$qualified_setup fn t() { let _ = <T as Tr>: :f(1..2); }" '1 1 1'
probe qualified_missing_callee "$qualified_setup fn t() { let _ = <T as Tr>::(1..2); }" '1 1 1'
probe qualified_missing_argument "$qualified_setup fn t() { let _ = <T as Tr>::f(1..2,,); }" '1 1 1'
probe qualified_inclusive_child_end "$qualified_setup fn t() { let _ = <T as Tr>::f(1..=); }" '1 1 1'
probe qualified_child_chain "$qualified_setup fn t() { let _ = <T as Tr>::f(1..2..3); }" '1 1 1'
probe qualified_child_ellipsis "$qualified_setup fn t() { let _ = <T as Tr>::f(1...2); }" '1 1 1'
probe qualified_inherent_excluded 'struct T; impl T { fn f(_: std::ops::Range<i32>) {} } fn t() { <T>::f(1..2); }' '0 0 0'
probe qualified_self_keyword_excluded "$qualified_setup impl T { fn t() { <Self as Tr>::f(1..2); } }" '0 0 0'

# One plain method suffix on a selected parenthesis receiver.
postfix_setup='trait Pick { fn pick(self, _: std::ops::RangeFull, _: std::ops::Range<i32>) -> i32; } impl Pick for std::ops::Range<i32> { fn pick(self, _: std::ops::RangeFull, _: std::ops::Range<i32>) -> i32 { 0 } }'
probe selected_paren_method "$postfix_setup fn t() { let _: i32 = (1..2).pick(.., (3..4),); }" '0 0 0'
probe method_tight_range_endpoints 'fn t() { let _: std::ops::RangeInclusive<usize> = (1..2).count()..=(3..4).count(); }' '0 0 0'
probe method_word_spacing 'fn t() { let _: usize = (1..2). count (); }' '0 0 0'
probe method_tighter_than_range 'fn t() { let _: std::ops::Range<i32> = 1..2i32.abs(); }' '0 0 0'
probe method_unresolved 'fn t() { let _ = (1..2).missing(); }' '0 0 1'
probe method_missing_argument 'fn t() { let _ = (1..2).count(,); }' '1 1 1'
probe method_missing_comma "$postfix_setup fn t() { let _ = (1..2).pick(0 1..2); }" '1 1 1'
probe method_child_inclusive_end "$postfix_setup fn t() { let _ = (1..2).pick(.., 3..=); }" '1 1 1'
probe method_child_ellipsis "$postfix_setup fn t() { let _ = (1..2).pick(.., 3...4); }" '1 1 1'
probe method_child_chain "$postfix_setup fn t() { let _ = (1..2).pick(.., 3..4..5); }" '1 1 1'
probe method_split_dot 'fn t() { let _ = (1..2). .count(); }' '1 1 1'
probe method_field_excluded 'fn t() { let _: i32 = (1..2).start; }' '0 0 0'
probe method_turbofish_excluded 'fn t() { let _: i32 = (1..2).sum::<i32>(); }' '0 0 0'
probe method_same_receiver_chain 'fn t() { let _: usize = (1..2).count().max(3); }' '0 0 0'
probe method_call_receiver_excluded 'fn f(r: std::ops::Range<i32>) -> std::ops::Range<i32> { r } fn t() { let _: usize = f(1..2).count(); }' '0 0 0'

# Chains of the same plain method envelope.
chain_setup='trait Steps { fn first(self, _: std::ops::RangeFull) -> Self; fn second(self, _: std::ops::Range<i32>) -> i32; } impl Steps for std::ops::Range<i32> { fn first(self, _: std::ops::RangeFull) -> Self { self } fn second(self, _: std::ops::Range<i32>) -> i32 { 0 } }'
probe chain_ordered_selected_arguments "$chain_setup fn t() { let _: i32 = (1..2).first(..,).second((3..4),); }" '0 0 0'
probe chain_tight_range_endpoints 'fn t() { let _: std::ops::RangeInclusive<usize> = (1..2).count().max(3)..=(4..7).count().min(8); }' '0 0 0'
probe chain_three_methods 'fn t() { let _: usize = (1..2).count().max(1).min(3); }' '0 0 0'
probe chain_in_range_iterator 'fn t() { for _ in (1..2).count().max(1)..5 {} }' '0 0 0'
probe chain_unknown_later_method 'fn t() { let _ = (1..2).count().missing(); }' '0 0 1'
probe chain_later_type_mismatch 'fn t() { let _ = (1..2).count().max(()); }' '0 0 1'
probe chain_later_missing_argument 'fn t() { let _ = (1..2).count().max(,); }' '1 1 1'
probe chain_later_inclusive_end "$chain_setup fn t() { let _ = (1..2).first(..).second(3..=); }" '1 1 1'
probe chain_later_ellipsis "$chain_setup fn t() { let _ = (1..2).first(..).second(3...4); }" '1 1 1'
probe chain_then_field 'fn t() { let _: i32 = (1..2).clone().start; }' '0 0 0'
probe chain_then_turbofish 'fn t() { let _: i32 = (1..2).clone().sum::<i32>(); }' '0 0 0'
probe chain_call_receiver_excluded 'fn f(r: std::ops::Range<i32>) -> std::ops::Range<i32> { r } fn t() { let _: usize = f(1..2).count().max(3); }' '0 0 0'
