#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/../../.."
script_dir="$PWD/scripts/starlark/frontend"
revision=4f4267fb140d1e8b91c9bce55cee2f809e8840dd
oracle=$(mktemp -d)
trap 'rm -rf "$oracle"' EXIT

lake build --wfail +Silmaril.Languages.Starlark.Frontend.Checks \
  +Silmaril.Languages.Starlark.Frontend.Module.Checks \
  +Silmaril.Languages.Starlark.Frontend.Module.Loader.Checks \
  +Silmaril.Languages.Starlark.Frontend.Module.Loader.KeywordOnlyChecks \
  +Silmaril.Languages.Starlark.Frontend.Module.Loader.PositionalCollectorChecks \
  +Silmaril.Languages.Starlark.Frontend.Module.Loader.KeywordCollectorChecks \
  +Silmaril.Languages.Starlark.Frontend.Module.Loader.LiveSpreadChecks \
  +Silmaril.Languages.Starlark.Frontend.Module.Loader.DefaultCallChecks \
  +Silmaril.Languages.Starlark.Frontend.Module.SpreadChecks \
  +Silmaril.Languages.Starlark.Frontend.Module.ComputedCallChecks \
  +Silmaril.Languages.Starlark.Frontend.Module.ReturnCallChecks \
  +Silmaril.Languages.Starlark.Frontend.Module.AssignmentCallChecks \
  +Silmaril.Languages.Starlark.Frontend.Module.PatternAssignmentChecks \
  +Silmaril.Languages.Starlark.Frontend.Module.GlobalPatternChecks \
  +Silmaril.Languages.Starlark.Frontend.Module.SubscriptAssignmentChecks \
  +Silmaril.Languages.Starlark.Frontend.Module.CallStatementChecks \
  +Silmaril.Languages.Starlark.Frontend.Module.LogicalCallChecks \
  +Silmaril.Languages.Starlark.Frontend.Module.ConditionalCallChecks \
  +Silmaril.Languages.Starlark.Frontend.Module.ForChecks \
  +Silmaril.Languages.Starlark.Frontend.Module.BoundMethodChecks \
  +Silmaril.Languages.Starlark.Frontend.Module.ListPopChecks \
  +Silmaril.Languages.Starlark.Frontend.Module.ListInsertChecks \
  +Silmaril.Languages.Starlark.Frontend.Module.ListSearchChecks \
  +Silmaril.Languages.Starlark.Frontend.Module.StringAffixChecks \
  +Silmaril.Languages.Starlark.Frontend.Module.StringSearchChecks \
  +Silmaril.Languages.Starlark.Frontend.Module.StringCaseConversionChecks \
  +Silmaril.Languages.Starlark.Frontend.Module.StringCaseChecks \
  +Silmaril.Languages.Starlark.Frontend.Module.StringCharacterChecks \
  +Silmaril.Languages.Starlark.Frontend.Module.StringIsSpaceChecks \
  +Silmaril.Languages.Starlark.Frontend.Module.StringJoinChecks \
  +Silmaril.Languages.Starlark.Frontend.Module.StringPartitionChecks \
  +Silmaril.Languages.Starlark.Frontend.Module.StringRemoveAffixChecks \
  +Silmaril.Languages.Starlark.Frontend.Module.StringReplaceChecks \
  +Silmaril.Languages.Starlark.Frontend.Module.StringSplitChecks \
  +Silmaril.Languages.Starlark.Frontend.Module.StringSplitLinesChecks \
  +Silmaril.Languages.Starlark.Frontend.Module.StringStripChecks \
  +Silmaril.Languages.Starlark.Frontend.Module.DictionaryMethodChecks \
  +Silmaril.Languages.Starlark.Frontend.Module.DictionarySnapshotChecks \
  +Silmaril.Languages.Starlark.Frontend.Module.DictionaryMutationChecks \
  +Silmaril.Languages.Starlark.Frontend.Module.DictionaryUpdateChecks \
  +Silmaril.Languages.Starlark.Frontend.Module.BranchCallChecks \
  +Silmaril.Languages.Starlark.Frontend.Module.ListDisplayChecks \
  +Silmaril.Languages.Starlark.Frontend.Module.TupleDisplayChecks \
  +Silmaril.Languages.Starlark.Frontend.Module.DictionaryDisplayChecks \
  +Silmaril.Languages.Starlark.Frontend.Module.ComprehensionChecks
lake env lean -DautoImplicit=false -DwarningAsError=true --run "$script_dir/Fixtures.lean" \
  "$oracle/fixtures.json"

git -C "$oracle" init -q
git -C "$oracle" fetch -q --depth 1 https://github.com/google/starlark-go.git "$revision"
git -C "$oracle" checkout -q --detach "$revision"
cd "$oracle"
go run "$script_dir/check.go" "$script_dir/spreads.go" "$script_dir/loops.go" < fixtures.json
