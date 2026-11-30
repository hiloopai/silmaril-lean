#!/usr/bin/env bash
# Builds the wiki fixture Git repository (SHA-1): commit 1 = v1/, commit 2 = v2/ (its child),
# with fixed identity, dates, messages and 0644 files, unsigned, so both commit OIDs are stable.
# Prints the commit and tree OIDs.
#
#   tools/wiki-cas/fixture/build-repo.sh <dest>    # <dest> must not exist
set -euo pipefail
export LC_ALL=C TZ=UTC
[[ $# -eq 1 ]] || { echo "usage: $0 <dest>" >&2; exit 2; }
dest=$1
[[ ! -e $dest ]] || { echo "build-repo: $dest already exists" >&2; exit 1; }
fixture=$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)
files=(lean-toolchain lakefile.toml Wiki.lean Wiki/Order.lean Wiki/Relation.lean)

# No user or system configuration (signing, hooks, excludes, attributes, autocrlf) and no
# inherited repository variables (GIT_DIR, GIT_INDEX_FILE, ...) can reach these commits.
# shellcheck disable=SC2046 # one variable name per word
unset $(git rev-parse --local-env-vars)
export GIT_CONFIG_GLOBAL=/dev/null GIT_CONFIG_NOSYSTEM=1
export GIT_AUTHOR_NAME="P10 fixture" GIT_AUTHOR_EMAIL=p10-fixture@invalid
export GIT_COMMITTER_NAME="P10 fixture" GIT_COMMITTER_EMAIL=p10-fixture@invalid
g() { git -C "$dest" -c core.fileMode=true -c core.autocrlf=false -c commit.gpgSign=false "$@"; }

git init --quiet --object-format=sha1 --initial-branch=main --template= "$dest"
commit() { # <version> <date> <message>
  g rm -r -q --cached --ignore-unmatch -- .
  find "$dest" -mindepth 1 -maxdepth 1 ! -name .git -exec rm -rf -- {} +
  # Lean sources are stored as *.lean.txt: they are fixture data for a separate Lake project,
  # not Silmaril sources, so the repository's axiom policy (scripts/check-accel-separation.sh)
  # does not apply to them. The fixture repository gets them under their real names.
  for f in "${files[@]}"; do
    src=$fixture/$1/$f
    [[ $f != *.lean ]] || src=$src.txt
    install -D -m 0644 -- "$src" "$dest/$f"
  done
  g add -- "${files[@]}"
  GIT_AUTHOR_DATE=$2 GIT_COMMITTER_DATE=$2 g commit --quiet --no-verify -m "$3"
}
commit v1 2026-11-22T00:00:00Z "wiki fixture v1: Wiki.Order and Wiki.Relation"
commit v2 2026-11-22T00:01:00Z "wiki fixture v2: rename le_trans3 binders, flip R_symm, add le_trans4"

for n in 1 2; do
  rev=HEAD~$((2 - n))
  echo "commit$n $(g rev-parse "$rev")"
  echo "tree$n $(g rev-parse "$rev^{tree}")"
done
