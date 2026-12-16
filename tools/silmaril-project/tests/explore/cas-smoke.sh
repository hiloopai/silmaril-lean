#!/usr/bin/env bash
# Smoke-test the Explorer on Hosted CAS after `silmaril-project cas publish-site` (pages.yml):
#
#   cas-smoke.sh SITE_URL RELEASE      RELEASE: `silmaril-project cas ref-cid <site CID>`
#
# The gateway must serve RELEASE at the site's paths, naming it in `x-cas-release` and its
# immutable copy in `x-cas-release-root: /_cas/releases/RELEASE/`; the page, its assets, data,
# docs and compiler payloads must answer 200; the database must answer a Range request (206, a
# `Content-Range` total and the SQLite header) both at the site path and under the release root,
# whose responses are `immutable`. The gateway caches a ref briefly, so this retries for up to two
# minutes until the published release is the one served.
set -uo pipefail
site=${1:?usage: cas-smoke.sh SITE_URL RELEASE}
site=${site%/}
release=${2:?usage: cas-smoke.sh SITE_URL RELEASE}
root="/_cas/releases/$release/"
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT

# get PATH [RANGE]: the status in $status, the headers in $tmp/h, the body in $tmp/b
get() {
  local args=(-sS --max-time 30 -D "$tmp/h" -o "$tmp/b" -w '%{http_code}' -H 'Accept-Encoding: identity')
  if [ -n "${2:-}" ]; then args+=(-r "$2"); fi
  status=$(curl "${args[@]}" "$site$1") || status=000
}
header() {
  tr -d '\r' < "$tmp/h" | awk -v name="$1" 'tolower(substr($0, 1, index($0, ":") - 1)) == name {
    sub(/^[^:]*:[ \t]*/, ""); print; exit }'
}
# (check runs in a subshell: fail ends it)
fail() { echo "$*"; exit 1; }

check() {
  get /
  [ "$status" = 200 ] || fail "/ answered HTTP $status"
  [ "$(header x-cas-release)" = "$release" ] || fail "/ serves release '$(header x-cas-release)', not $release"
  [ "$(header x-cas-release-root)" = "$root" ] || fail "/ names release root '$(header x-cas-release-root)', not $root"
  local path
  for path in /explore-sw.js /explore-mermaid.js /explore-assets/app.js /explore-assets/app.css \
      /explore-assets/legacy.js /explore-data/bootstrap.json /data/bootstrap.json \
      /_docs/projects/README.md /_docs/ssa/README.md /_docs/ssa/guides/ssa.md /compiler/api/problems.json \
      /compiler/integration.json "$root" "${root}explore-assets/app.js"; do
    get "$path"
    [ "$status" = 200 ] || fail "$path answered HTTP $status"
  done
  for path in "$root" "${root}explore-assets/app.js"; do
    get "$path"
    header cache-control | grep -qi immutable || fail "$path is not immutable ($(header cache-control))"
  done
  for path in /project.sqlite "${root}project.sqlite"; do
    get "$path" 0-99
    [ "$status" = 206 ] || fail "$path answered a Range request with HTTP $status"
    header content-range | grep -Eq '^bytes 0-99/[0-9]+$' || fail "$path: Content-Range '$(header content-range)'"
    head -c 16 "$tmp/b" | cmp -s - <(printf 'SQLite format 3\0') || fail "$path: not the SQLite header"
  done
  header cache-control | grep -qi immutable || fail "${root}project.sqlite is not immutable ($(header cache-control))"
}

for attempt in $(seq 1 24); do
  if out=$(check); then
    echo "Hosted CAS: $site serves release $release; ${root} is immutable; the database answers Range requests"
    exit 0
  fi
  echo "attempt $attempt: $out"
  sleep 5
done
echo "::error::$site does not serve release $release as expected"
exit 1
