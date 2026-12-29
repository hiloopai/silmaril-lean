#!/usr/bin/env bash
# Regenerate pinned certificates and compare logical and packed parser rows.
set -euo pipefail
cd "$(dirname "$0")/../.."
root=$PWD
push_checks=0
source_only=0
automaton_only=0
first_only=0
lookahead_only=0
actions_only=0
control_output=()
while (( $# )); do
  case $1 in
    --push) push_checks=1; shift ;;
    --source-only) source_only=1; shift ;;
    --automaton-only) automaton_only=1; shift ;;
    --first-only) first_only=1; shift ;;
    --lookahead-only) lookahead_only=1; shift ;;
    --actions-only) actions_only=1; shift ;;
    --emit-control)
      [[ $# -ge 2 ]] || { echo "--emit-control requires an output directory" >&2; exit 2; }
      control_output=(--write "$2"); shift 2 ;;
    *)
      echo "usage: $0 [--push] [--emit-control OUTPUT_ROOT]" >&2
      echo "       $0 [--source-only] [--automaton-only] [--first-only] [--lookahead-only] [--actions-only]" >&2
      exit 2 ;;
  esac
done
scoped=$((source_only || automaton_only || first_only || lookahead_only || actions_only))
if (( scoped && (push_checks || ${#control_output[@]}) )); then
  echo "--push and --emit-control require the full suite" >&2
  exit 2
fi
checker=.lake/build/bin/sqlite-lemon-tables
source_checker=.lake/build/bin/sqlite-lemon-source
if (( ! scoped )) && [[ ! -x "$source_checker" || ! -x "$checker" ]]; then
  echo "missing built checker executables; run 'lake build --wfail sqlite-lemon-tables' first" >&2
  exit 1
fi
tool=tools/sqlite-lemon
fixtures=tests/formats/sqlite-lemon
receipt=$tool/pins.json
tmp=$(mktemp -d)
# Drain setup, build and profile workers before removing their scratch tree.
trap 'wait; rm -rf "$tmp"' EXIT

pins=$(python3 - "$receipt" <<'PYJSON'
import json
import sys

with open(sys.argv[1]) as receipt:
    data = json.load(receipt)
hashes = data["sha256"]
print(data["revision"], data["sourceBase"], data["archiveBase"],
      *(hashes[path] for path in ("tool/lemon.c", "tool/lempar.c", "src/parse.y",
                                "sqlite.tar.gz", "default.lemon", "extended.lemon")))
PYJSON
)
read -r pin source_base archive_base lemon_sha template_sha grammar_sha archive_sha default_sha extended_sha <<< "$pins"
grammar=$tmp/sqlite-parse.y
base="$source_base/$pin"
curl -fsSL --retry 3 "$base/tool/lemon.c" -o "$tmp/lemon.c"
curl -fsSL --retry 3 "$base/tool/lempar.c" -o "$tmp/lempar.c"
curl -fsSL --retry 3 "$base/src/parse.y" -o "$grammar"
printf '%s  %s\n' "$lemon_sha" "$tmp/lemon.c" "$template_sha" "$tmp/lempar.c" \
  "$grammar_sha" "$grammar" | sha256sum --check

fetch_sqlite() {
  curl -fsSL --retry 3 "$archive_base/$pin" -o "$tmp/sqlite.tar.gz"
  printf '%s  %s\n' "$archive_sha" "$tmp/sqlite.tar.gz" | sha256sum --check
  mkdir "$tmp/sqlite"
  tar -xzf "$tmp/sqlite.tar.gz" --strip-components=1 -C "$tmp/sqlite"
}

# Only the read-only push suite overlaps work. The plain compiler and
# verified source archive are independent of the instrumented export.
parallel_push=$((push_checks && ! ${#control_output[@]}))
if (( parallel_push )); then
  cc -O2 "$tmp/lemon.c" -o "$tmp/lemon" &
  lemon_pid=$!
  fetch_sqlite > "$tmp/archive.log" &
  archive_pid=$!
fi

awk '
  /^PRIVATE void buildshifts\(struct lemon \*, struct state \*\);/ {
    print "#include \"logical-export.inc\""
    print "#include \"source-export.inc\""
    helpers++
  }
  /^  Parse\(&lem\);$/ {
    print "  source_probe = rpflag;"
    parse++
  }
  /^    Reprint\(&lem\);$/ {
    print "    source_dump(&lem);"
    print "    return 0;"
    source++
  }
  { print }
  /^  preprocess_input\(filebuf\);$/ {
    print "  if( source_probe ) source_input = filebuf;"
    input++
  }
  /^          rp->index = psp->gp->nrule\+\+;$/ {
    print "          if( source_probe ) printf(\"offset %d %td\\n\", rp->index, psp->tokenstart - source_input);"
    offset++
  }
  /^          sp->assoc = psp->declassoc;$/ {
    print "          if( source_probe ) source_priority(sp);"
    priority++
  }
  /^          sp->fallback = psp->fallback;$/ {
    print "          if( source_probe ) printf(\"fallback %s %s\\n\", sp->name, sp->fallback->name);"
    fallback++
  }
  /^    newstp = getstate\(lemp\);$/ {
    print "    logical_edge(stp, sp, newstp);"
    edges++
  }
  /^    FindActions\(&lem\);$/ {
    print "    logical_dump(&lem);"
    print "    if( lem.errorcnt ) return 1;"
    logical++
  }
  /^    ResortStates\(&lem\);$/ {
    print "    packed_identities(&lem);"
    packed++
  }
  END {
    if (helpers != 1 || parse != 1 || source != 1 || input != 1 || offset != 1 ||
        priority != 1 || fallback != 1 ||
        edges != 1 || logical != 1 || packed != 1) exit 1
  }
' "$tmp/lemon.c" > "$tmp/export.c"
cc -O2 -I "$root/$tool" "$tmp/export.c" -o "$tmp/export"

extended_macros=(SQLITE_ENABLE_UPDATE_DELETE_LIMIT SQLITE_ENABLE_ORDERED_SET_AGGREGATES)
certificate=Silmaril/Formats/Sqlite/Grammar/Lemon/Pinned

check_source_certificate() {
  (
    cd "$tmp"
    cp "$grammar" parse.y
    # Keep byte offsets while letting Lemon's reader see both arms of each guard.
    LC_ALL=C sed -E '/^%(if|ifdef|ifndef|else|endif)([[:space:]]|$)/s/./ /g' parse.y > all.y
    ./export -g all.y > all.source
    ./export -g parse.y > default.source
    ./export -g "${extended_macros[@]/#/-D}" parse.y > extended.source
    python3 -I "$root/$tool/source-certificate.py" parse.y Input.lean \
      all.source default.source extended.source > Native.lean
  )
  cmp "$tmp/Input.lean" "$certificate/Input.lean"
  cmp "$tmp/Native.lean" "$certificate/Native.lean"
  echo "SQLite source certificate inputs match pinned parse.y and both native grammars"
}

check_automaton_certificate() {
  local profile=$1
  python3 -I "$tool/automaton-certificate.py" "$profile" "$tmp/native" | \
    cmp - "$certificate/Construction/${profile^}.lean"
  echo "SQLite $profile LR(0) witness matches the pinned native export"
}

check_first_certificate() {
  local profile=$1
  python3 -I "$tool/automaton-certificate.py" "$profile" "$tmp/native" \
    --first-report "$tmp/parse.out" | cmp - "$certificate/First/${profile^}.lean"
  echo "SQLite $profile nullable and FIRST witness matches Lemon's Symbols report"
}

check_lookahead_certificate() {
  local profile=$1
  python3 -I "$tool/automaton-certificate.py" "$profile" "$tmp/native" --lookahead | \
    cmp - "$certificate/Lookahead/${profile^}.lean"
  echo "SQLite $profile ranked lookahead witness matches the pinned native export"
}

check_action_certificate() {
  local profile=$1
  python3 -I "$tool/automaton-certificate.py" "$profile" "$tmp/native" --actions | \
    cmp - "$certificate/Actions/${profile^}.lean"
  echo "SQLite $profile ordered logical action rows match the pinned native export"
}

if (( source_only || ! scoped )); then
  check_source_certificate
fi
if (( scoped )); then
  if (( automaton_only || first_only || lookahead_only || actions_only )); then
    report=(-q)
    if (( first_only )); then report=(-b); fi
    cp "$grammar" "$tmp/parse.y"
    for profile in default extended; do
      flags=()
      if [[ "$profile" == extended ]]; then flags=("${extended_macros[@]/#/-D}"); fi
      "$tmp/export" "${report[@]}" -l -T"$tmp/lempar.c" "${flags[@]}" "$tmp/parse.y" > "$tmp/native"
      if (( automaton_only )); then check_automaton_certificate "$profile"; fi
      if (( first_only )); then check_first_certificate "$profile"; fi
      if (( lookahead_only )); then check_lookahead_certificate "$profile"; fi
      if (( actions_only )); then check_action_certificate "$profile"; fi
    done
  fi
  exit 0
fi

if (( parallel_push )); then
  wait "$lemon_pid"
  archive_status=0
  wait "$archive_pid" || archive_status=$?
  cat "$tmp/archive.log"
  if (( archive_status )); then exit "$archive_status"; fi
else
  cc -O2 "$tmp/lemon.c" -o "$tmp/lemon"
  if (( push_checks )); then fetch_sqlite; fi
fi

build_amalgamation() {
  local build=$1
  shift
  mkdir "$build"
  (
    cd "$build" &&
      "$tmp/sqlite/configure" --disable-shared --disable-tcl &&
      make -j2 sqlite3.c OPTS="$*"
  ) > "$tmp/sqlite-build.log" 2>&1 || { cat "$tmp/sqlite-build.log" >&2; return 1; }
}

push_trace() {
  local label=$1
  shift
  local flags=("$@") build="$tmp/$label" entry
  if [[ "$label" == push-fixture ]]; then
    awk -f "$tool/trace-lemon-push.awk" "$tmp/parse.c" > "$tmp/push.c"
    cc -O0 -I "$tool" "$tmp/push.c" -o "$tmp/push"
  else
    # The amalgamation must use the checked grammar, including its build flags.
    # Only the input pathname and line directives differ from the -l probe.
    cmp <(sed '1,3d; /^#line /d' "$build/parse.c") <(sed '1,3d; /^#line /d' "$tmp/parse.c")
    cc -D_GNU_SOURCE -D_HAVE_SQLITE_CONFIG_H -DBUILD_sqlite -DNDEBUG -O2 -fPIC \
      "${flags[@]}" -I "$build" -I "$tmp/sqlite/src" -c "$fixtures/LemonAbi.c" -o "$build/parse.o"
    nm -g --defined-only "$build/parse.o" > "$build/exports"
    for entry in sqlite3Parser{,Init,Alloc,Finalize,Free,Fallback}; do
      awk -v name="$entry" '$2 == "T" && $3 == name { found++ } END { exit found != 1 }' "$build/exports"
    done
    if [[ "$(uname -s)" == Linux && "$(uname -m)" == x86_64 ]]; then
      echo "$label: standalone parser signatures, Linux x86-64 LP64 object layout, and six exported entry points checked"
    else
      echo "$label: standalone parser signatures and six exported entry points checked (x86-64 LP64 layout asserts skipped on $(uname -s)/$(uname -m))"
    fi
    awk -f "$tool/trace-lemon-push.awk" "$build/sqlite3.c" > "$build/sqlite3-trace.c"
    cc -D_GNU_SOURCE -O0 "${flags[@]}" -I "$tool" -I "$build" \
      "$fixtures/LemonPushNative.c" -ldl -lm -pthread -o "$tmp/push"
  fi
  "$tmp/push" > "$tmp/push-data"
}

compare() {
  local label=$1 source=$2 conflicts=$3
  shift 3
  local flags=() report=(-q) macro status=0 plain_status=0
  if [[ "$label" == sqlite-* ]]; then report=(-b); fi
  for macro in "$@"; do flags+=("-D$macro"); done
  # Each profile builds in its own directory. Only push_trace reads the
  # amalgamation; keep the parser comparison ahead of all ABI/trace probes.
  local build_pid
  if (( parallel_push )) && [[ "$label" == sqlite-* ]]; then
    build_amalgamation "$tmp/$label" "${flags[@]}" &
    build_pid=$!
  fi
  cp "$source" "$tmp/parse.y"
  "$tmp/export" "${report[@]}" -l -T"$tmp/lempar.c" "${flags[@]}" "$tmp/parse.y" \
    > "$tmp/native" 2> "$tmp/lemon.err" || status=$?
  if [[ "$conflicts" == 0 ]]; then
    if [[ "$status" != 0 || -s "$tmp/lemon.err" ]]; then
      cat "$tmp/lemon.err" >&2
      return 1
    fi
  elif [[ "$status" != 1 || $(cat "$tmp/lemon.err") != "$conflicts parsing conflicts." ]]; then
    cat "$tmp/lemon.err" >&2
    return 1
  fi

  # Verify that the identity probes left the emitted parser byte-identical.
  mv "$tmp/parse.c" "$tmp/probed.c"
  "$tmp/lemon" -q -l -T"$tmp/lempar.c" "${flags[@]}" "$tmp/parse.y" \
    2> "$tmp/plain.err" || plain_status=$?
  [[ "$plain_status" == "$status" ]]
  cmp "$tmp/lemon.err" "$tmp/plain.err"
  cmp "$tmp/probed.c" "$tmp/parse.c"
  case "$label" in
    sqlite-default)
      check_source default "$default_sha" "${flags[@]}"
      check_automaton_certificate default
      check_first_certificate default
      check_lookahead_certificate default
      check_action_certificate default
      ;;
    sqlite-extended)
      check_source extended "$extended_sha" "${flags[@]}"
      check_automaton_certificate extended
      check_first_certificate extended
      check_lookahead_certificate extended
      check_action_certificate extended
      ;;
  esac
  if [[ "$label" == sqlite-* ]]; then
    "$checker" --emit-control "$label" "$source" "$tmp/native" "$tmp/control.json" "$@"
    python3 -I "$tool/emit-control.py" "${label#sqlite-}" "$tmp/parse.c" "$tmp/control.json" "${control_output[@]}"
  fi

  # Keep the actual table declarations and the two unmodified C lookup
  # functions. The SQLite semantic actions and includes are outside this probe.
  awk '
    BEGIN { print "#include <assert.h>\n#include <stdio.h>" }
    /^#define (YYCODETYPE|YYACTIONTYPE|YYNOCODE|YYNSTATE|YYNTOKEN|YYNRULE|YYFALLBACK|YYWILDCARD|YYERRORSYMBOL|YY_ACTTAB_COUNT|YY_NLOOKAHEAD|YY_SHIFT_COUNT|YY_REDUCE_COUNT|YY_(MIN|MAX)_SHIFT(REDUCE)?|YY_(MIN|MAX)_REDUCE|YY_(ERROR|ACCEPT|NO)_ACTION)[ \t]/ {
      print
    }
    /^static const .* (yy_action|yy_lookahead|yy_shift_ofst|yy_reduce_ofst|yy_default|yyFallback|yyRuleInfoLhs|yyRuleInfoNRhs)\[\] = \{/ {
      array = 1
      if ($0 ~ / yyFallback\[\]/) {
        print "#ifdef YYFALLBACK"
        fallback = 1
      }
      arrays++
    }
    array { print }
    array && /^};$/ {
      if (fallback) print "#endif"
      array = fallback = 0
    }
    /^static YYACTIONTYPE yy_find_(shift|reduce)_action\(/ {
      if (functions == 0) {
        print "#if defined(YYFALLBACK) || defined(YYWILDCARD)"
        print "static FILE *yyTraceFILE;"
        print "static const char *yyTracePrompt, *yyTokenName[YYNOCODE];"
        print "#endif"
      }
      lookup = 1
      functions++
    }
    lookup { print }
    lookup && /^}$/ { lookup = 0 }
    END {
      if ((arrays != 7 && arrays != 8) || functions != 2 || array || lookup) exit 1
      print "#include \"packed-export.inc\""
    }
  ' "$tmp/parse.c" > "$tmp/packed.c"
  cc -O2 -Wall -Wextra -Werror -I "$root/$tool" "$tmp/packed.c" -o "$tmp/packed"
  "$tmp/packed" > "$tmp/packed-data"
  if (( push_checks )) && [[ "$label" == sqlite-* || "$label" == push-fixture ]]; then
    if [[ "$label" == sqlite-* ]]; then
      if (( parallel_push )); then
        wait "$build_pid"
      else
        build_amalgamation "$tmp/$label" "${flags[@]}"
      fi
    fi
    push_trace "$label" "${flags[@]}"
    "$checker" --compare-push "$label" "$source" "$tmp/native" "$tmp/packed-data" "$tmp/push-data" "$@"
  else
    "$checker" --compare-packed "$label" "$source" "$tmp/native" "$tmp/packed-data" "$@"
  fi
}

check_source() {
  local profile=$1 hash=$2
  shift 2
  (
    cd "$tmp"
    ./lemon -E "$@" parse.y > "$profile.y"
    ./lemon -g "$@" parse.y > "$profile.lemon"
    printf '%s  %s\n' "$hash" "$profile.lemon" | sha256sum --check
  )
  "$source_checker" "$profile" "$grammar" "$tmp/$profile.y" "$tmp/$profile.lemon" "$tmp/native"
}

"$source_checker"
"$checker"

if (( parallel_push )); then
  # Overlap the two out-of-tree SQLite builds, sharing only pinned inputs
  # and tools. Keep stdout in profile order and --emit-control writes serial.
  (
    # The parent cannot wait for this subshell's build on early failure.
    trap 'wait' EXIT
    mkdir "$tmp/extended"
    ln -s ../{sqlite,lemon,lempar.c,export} "$tmp/extended/"
    tmp=$tmp/extended
    compare sqlite-extended "$grammar" 0 "${extended_macros[@]}"
  ) > "$tmp/extended.log" &
  extended_pid=$!
  compare sqlite-default "$grammar" 0
  status=0
  wait "$extended_pid" || status=$?
  cat "$tmp/extended.log"
  if (( status )); then exit "$status"; fi
else
  compare sqlite-default "$grammar" 0
  compare sqlite-extended "$grammar" 0 "${extended_macros[@]}"
fi
compare precedence "$fixtures"/fixtures/lemon-precedence.y 0
compare lalr-merge "$fixtures"/fixtures/lemon-lalr-merge.y 3
compare lookup "$fixtures"/fixtures/lemon-lookup.y 0

# Also exercise the native lookup fixture with the intact parser.
cc -O2 "$tmp/parse.c" -o "$tmp/lookup"
"$tmp/lookup"

if (( push_checks )); then
  compare push-fixture "$fixtures"/fixtures/lemon-push.y 0
fi
