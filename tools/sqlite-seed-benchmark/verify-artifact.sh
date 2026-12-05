#!/usr/bin/env bash
set -euo pipefail

test "$GITHUB_REPOSITORY" = hiloopai/silmaril-lean
test "$GITHUB_REF" = refs/heads/benchmark/sqlite-strict-seed-7644
test "$GITHUB_SHA" = "$WORKFLOW_SHA"
[[ "$ARTIFACT_ID" =~ ^[1-9][0-9]*$ ]]
archive_hash=${ARTIFACT_DIGEST#sha256:}
[[ "$archive_hash" =~ ^[0-9a-f]{64}$ ]]
[[ "$SEED_SHA256" =~ ^[0-9a-f]{64}$ ]]

repo="repos/$GITHUB_REPOSITORY"
run=$(gh api "$repo/actions/runs/$GITHUB_RUN_ID/attempts/$GITHUB_RUN_ATTEMPT" |
  jq -ce --arg id "$GITHUB_RUN_ID" --arg attempt "$GITHUB_RUN_ATTEMPT" \
    --arg branch "${GITHUB_REF#refs/heads/}" --arg sha "$WORKFLOW_SHA" '
    select((.id | tostring) == $id and (.run_attempt | tostring) == $attempt
      and .workflow_id == 435881794 and .event == "workflow_dispatch" and .head_branch == $branch and .head_sha == $sha
      and .repository.full_name == "hiloopai/silmaril-lean"
      and .head_repository.full_name == .repository.full_name
      and .path == ".github/workflows/sqlite-replay-ledger.yml")')
artifact_name="sqlite-dependencies-$GITHUB_RUN_ID-$GITHUB_RUN_ATTEMPT"
gh api "$repo/actions/artifacts/$ARTIFACT_ID" |
  jq -e --argjson run "$run" --arg id "$ARTIFACT_ID" --arg name "$artifact_name" \
    --arg digest "sha256:$archive_hash" '
    (.id | tostring) == $id and .name == $name and (.expired | not)
    and .digest == $digest and .created_at >= $run.run_started_at
    and .workflow_run.id == $run.id and .workflow_run.head_sha == $run.head_sha
    and .workflow_run.head_branch == $run.head_branch
    and .workflow_run.repository_id == $run.repository.id
    and .workflow_run.head_repository_id == $run.repository.id' >/dev/null

directory=$1
mkdir -p "$directory"
gh api --allow-escape-sequences "$repo/actions/artifacts/$ARTIFACT_ID/zip" > "$directory/seed.zip"
printf '%s  %s\n' "$archive_hash" "$directory/seed.zip" | sha256sum -c
test "$(unzip -Z1 "$directory/seed.zip")" = dependencies.tar.zst
unzip -p "$directory/seed.zip" dependencies.tar.zst > "$directory/dependencies.tar.zst"
printf '%s  %s\n' "$SEED_SHA256" "$directory/dependencies.tar.zst" | sha256sum -c
rm "$directory/seed.zip"
printf 'Verified producer run %s attempt %s, artifact %s, and both digests\n' \
  "$GITHUB_RUN_ID" "$GITHUB_RUN_ATTEMPT" "$ARTIFACT_ID"
