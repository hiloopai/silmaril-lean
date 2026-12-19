#!/usr/bin/env bash
# The AArch64 differential harness (untrusted tooling): build it and run it under qemu.
#
#   tools/aarch64-difftest/run.sh build OUTDIR       # write OUTDIR/harness and harness.sha256
#   tools/aarch64-difftest/run.sh qemu [--runs]      # build, run under qemu-aarch64, print vectors
#   tools/aarch64-difftest/run.sh check-smoke FILE   # check a vector file (cases or runs)
#
# Everything runs in the corpus toolchain image (corpus/toolchain/image.sh builds it; it is
# never pulled), with no network and the sources of this directory mounted read-only.
# `build` runs as the caller's user and writes only OUTDIR. `qemu` builds in the container's
# /tmp (build messages on stderr) and prints the vector file on stdout (the cases, or with
# `--runs` the fixture runs); its exit status is the harness's. `check-smoke` reads the file's
# `# format:` line and checks it against cases.txt, or runs.txt and fixtures/pinned/words.txt.
# On an arm64 Linux machine, run a built harness with native.sh. README.md has the formats.
set -euo pipefail
HERE=$(cd "$(dirname "$0")" && pwd)
IMAGE=silmaril-corpus-toolchain:trixie-20251103

usage() {
  sed -n '4,6p' "$0" | sed 's/^# *//' >&2
  exit 2
}

# A path given to `docker run -v` must not contain `:` or `,` (the option's separators).
mountable() {
  case "$1" in
    *:* | *,*) echo "error: the path $1 contains ':' or ',', which docker -v cannot mount" >&2
      exit 1 ;;
  esac
}

dock() {
  mountable "$HERE"
  docker run --rm --pull=never --network none -e LC_ALL=C -e TZ=UTC \
    -v "$HERE:/src:ro" "$@"
}

case "${1:-}" in
  build)
    [ $# -eq 2 ] || usage
    mountable "$2"
    mkdir -p "$2"
    OUT=$(cd "$2" && pwd)
    mountable "$OUT"
    # The files must belong to the caller. With rootless Docker the container's root is the
    # caller already, and another user id would be someone else; otherwise run as the caller.
    user=()
    if [[ $(docker info --format '{{json .SecurityOptions}}' 2>/dev/null) != *rootless* ]]; then
      user=(--user "$(id -u):$(id -g)")
    fi
    dock "${user[@]}" -v "$OUT:/out" "$IMAGE" \
      python3 -I /src/gen.py build --src /src --out /out
    ;;
  qemu)
    mode=()
    if [ $# -eq 2 ] && [ "$2" = --runs ]; then
      mode=(--runs)
    elif [ $# -ne 1 ]; then
      usage
    fi
    dock "$IMAGE" bash -c '
      set -euo pipefail
      python3 -I /src/gen.py build --src /src --out /tmp/harness-out >&2
      cd /tmp/harness-out
      qv=$(qemu-aarch64 --version | head -n1)
      pv=$(dpkg-query -W -f "\${Version}" qemu-user)
      exec qemu-aarch64 ./harness "$@" --oracle "$qv [qemu-user $pv]" \
        --harness-sha256 "$(cut -d" " -f1 harness.sha256)"
    ' bash ${mode[@]+"${mode[@]}"}
    ;;
  check-smoke)
    [ $# -eq 2 ] || usage
    [ -f "$2" ] && [ -r "$2" ] || { echo "error: cannot read $2" >&2; exit 1; }
    FILE=$(cd "$(dirname "$2")" && pwd)/$(basename "$2")
    mountable "$FILE"
    dock -v "$FILE:/vectors.txt:ro" "$IMAGE" \
      python3 -I /src/gen.py check-smoke /vectors.txt --cases /src/cases.txt \
        --runs /src/runs.txt --words /src/fixtures/pinned/words.txt
    ;;
  *)
    usage
    ;;
esac
