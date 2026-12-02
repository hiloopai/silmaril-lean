#!/usr/bin/env bash
set -euo pipefail

if [[ $# != 2 ]]; then
  echo "usage: $0 ACL2_CHECKOUT NEW_RESULTS_DIRECTORY" >&2
  exit 2
fi

acl2_root=$(cd "$1" && pwd)
pin=bc6f4f49e81a0711214a8d91f0d06e0e084d2204
acl2="$acl2_root/saved_acl2"
if [[ $(git -C "$acl2_root" rev-parse HEAD) != "$pin" || ! -x "$acl2" ]]; then
  echo "Build saved_acl2 in an ACL2 checkout at $pin first." >&2
  exit 2
fi

fixtures=$(cd "$(dirname "$0")" && pwd)
books="$fixtures/../../tests/acl2"
mkdir "$2"
cd "$2"
results=$PWD
cp "$fixtures"/{observe.lsp,SHA256SUMS} .
cp "$books/package-replay"/{setup.lsp,use-spine.lisp} "$books/package-recursive/copy-spine.lisp" .
sha256sum -c SHA256SUMS

export ACL2_CUSTOMIZATION=NONE
check_log() {
  if grep -Eq '^ACL2 (Error|Warning \[Uncertified\]|!>Unhandled)|\*\*\*\*\*\*\*\* FAILED' "$1"; then
    cat "$1" >&2
    return 1
  fi
}

# Each book is certified in a separate fresh ACL2 process. The consumer's
# include-book loads the producer through the producer's certificate.
for book in copy-spine use-spine; do
  "$acl2" > "$book.certify.log" 2>&1 <<LISP
(ld "setup.lsp")
(certify-book "$book" 3 nil)
(quit)
LISP
  check_log "$book.certify.log"
  test -s "$book.cert"
done
sha256sum copy-spine.cert use-spine.cert > certificates.sha256

observe() {
  local cert
  for cert in copy-spine.cert use-spine.cert; do
    if [[ ! -s "$cert" ]]; then
      printf 'Missing or empty certificate: %s\n' "$cert" >&2
      return 1
    fi
  done
  if ! sha256sum -c --status "$results/certificates.sha256"; then
    echo "Certificate hash mismatch." >&2
    return 1
  fi
  "$acl2" < observe.lsp > observe.log 2>&1 || return 1
  check_log observe.log || return 1
  grep -Fq 'ACL2 !> :PASSED' observe.log &&
    grep -Fq 'ACL2 !> :SILMARIL-PACKAGE-REPLAY-PASSED' observe.log
}

observe
echo "ACL2 8.7 certified both books and replayed the consumer include in a fresh session."

check_failure() (
  local directory=$1 certificate=$2 reason=$3
  mkdir "$directory"
  cp copy-spine.cert use-spine.cert "$directory/"
  cd "$directory"
  if [[ "$directory" == wrong-producer ]]; then
    cp use-spine.cert "$certificate"
  else
    rm -- "$certificate"
  fi
  if observe > preflight.log 2>&1; then
    echo "Unexpected success for $directory." >&2
    exit 1
  fi
  grep -Fx "$reason" preflight.log
  test ! -e observe.log
)

check_failure missing-producer copy-spine.cert 'Missing or empty certificate: copy-spine.cert'
check_failure missing-consumer use-spine.cert 'Missing or empty certificate: use-spine.cert'
check_failure wrong-producer copy-spine.cert 'Certificate hash mismatch.'
