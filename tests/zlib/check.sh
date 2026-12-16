#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/../.."
if (( $# != 0 )); then
  echo "usage: $0" >&2
  exit 2
fi

python=${PYTHON:-python3}
archives=${ZLIB_ARCHIVE_DIR:-}
if [[ -z $archives ]]; then
  archives=$(mktemp -d)
  trap 'rm -rf -- "$archives"' EXIT
  for v in 1.4 1.3.1; do
    curl --fail --silent --show-error --location --retry 3 \
      --proto '=https' --proto-redir '=https' \
      "https://github.com/madler/zlib/releases/download/v$v/zlib-$v.tar.gz" \
      -o "$archives/zlib-$v.tar.gz"
  done
fi

module=Silmaril.Formats.Compression.Zlib.Native
lake --wfail build "+$module.Checks" "+$module.Axioms"
for v in 1.4 1.3.1; do
  "$python" tests/zlib/native.py "$archives/zlib-$v.tar.gz"
done
lake env leanchecker --fresh "$module.Checks"
echo 'Native zlib checks and fresh replay passed'
