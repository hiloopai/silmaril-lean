#!/usr/bin/env bash
set -euo pipefail

if [[ $# != 2 ]]; then
  echo "usage: $0 ACL2_CHECKOUT NEW_RESULTS_DIRECTORY" >&2
  exit 2
fi

acl2_root=$(cd "$1" && pwd)
fixtures=$(cd "$(dirname "$0")" && pwd)
mkdir "$2"
results=$(cd "$2" && pwd)
wrapped_checkout=$(mktemp -d)
trap 'rm -rf -- "$wrapped_checkout"' EXIT
ln -s "$(git -C "$acl2_root" rev-parse --absolute-git-dir)" "$wrapped_checkout/.git"
cat > "$wrapped_checkout/saved_acl2" <<'BASH'
#!/usr/bin/env bash
set -euo pipefail
"$SILMARIL_REAL_ACL2"
if [[ -s package-home.cert && -s package-use.cert ]]; then
  rm -- "$SILMARIL_OMIT_CERTIFICATE"
  printf '\nRemoved %s after certification.\n' "$SILMARIL_OMIT_CERTIFICATE"
fi
BASH
chmod +x "$wrapped_checkout/saved_acl2"

for certificate in package-home.cert package-use.cert; do
  run="$results/missing-${certificate%.cert}"
  if SILMARIL_REAL_ACL2="$acl2_root/saved_acl2" SILMARIL_OMIT_CERTIFICATE="$certificate" \
    "$fixtures/check-native.sh" "$wrapped_checkout" "$run" > "$run.log" 2>&1; then
    echo "Native replay accepted a missing $certificate" >&2
    exit 1
  fi
  grep -Fx "Removed $certificate after certification." "$run/certify.log"
  grep -Fx "Missing or empty ACL2 certificate: $certificate" "$run.log"
  test ! -e "$run/observe.log"
done
