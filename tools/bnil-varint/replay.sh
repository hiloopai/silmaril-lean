#!/usr/bin/env bash
set -euo pipefail

here=$(cd "$(dirname "$0")" && pwd)
repo=$(cd "$here/../.." && pwd)
pin=github:NixOS/nixpkgs/b6018f87da91d19d0ab4cf979885689b469cdd41
veir_pin=e1680c0413286d7d85b54c48359bd498d6b6bbf1
export PATH="$HOME/.elan/bin:$PATH"
bootstrap=false
if [[ ${1:-} == --bootstrap ]]; then
  bootstrap=true
  shift
fi
if (( $# )); then
  echo 'usage: replay.sh [--bootstrap]' >&2
  exit 2
fi

find_bin() {
  local override=$1 local_path=$2 name=$3
  if [[ -n "$override" ]]; then
    command -v "$override"
  elif [[ -x "$local_path" ]]; then
    printf '%s\n' "$local_path"
  else
    command -v "$name"
  fi
}

require_command() {
  if ! command -v "$1" >/dev/null; then
    printf 'Missing prerequisite: %s. %s\n' "$1" "$2" >&2
    exit 1
  fi
}

for tool in lean lake python3 sha256sum realpath mktemp; do
  require_command "$tool" 'Install the host tools listed in tools/bnil-varint/README.md.'
done
require_command "${CC:-gcc}" 'Install GCC and its GMP and zlib development libraries, or set CC.'
if [[ $bootstrap == true ]]; then
  require_command elan 'Install Elan to bootstrap the pinned Lean toolchains.'
fi

nix_install() {
  local nix_bin
  if ! nix_bin=$(find_bin "${NIX_BIN:-}" /tmp/bnil-nix/bin/nix nix); then
    echo 'Missing prerequisite: Nix. Install Nix or set SAIL_BIN and VEIR_BIN to pre-installed tools and put z3 on PATH.' >&2
    exit 1
  fi
  "$nix_bin" --extra-experimental-features 'nix-command flakes' build "$pin#$1" --out-link "$2"
}

if ! sail=$(find_bin "${SAIL_BIN:-}" /tmp/sail-tool/bin/sail sail); then
  if [[ $bootstrap == true && -z ${SAIL_BIN:-} ]]; then
    nix_install ocamlPackages.sail /tmp/sail-tool
    sail=/tmp/sail-tool/bin/sail
  else
    echo 'Sail 0.20.0 required. Set SAIL_BIN or pass --bootstrap with Nix installed.' >&2
    exit 1
  fi
fi
version=$("$sail" --version)
if [[ $version != 'Sail 0.20.0' && $version != 'Sail 0.20.0 ('* ]]; then
  echo "Expected Sail 0.20.0, got $version" >&2
  exit 1
fi
if [[ -x /tmp/sail-z3/bin/z3 ]]; then
  export PATH="/tmp/sail-z3/bin:$PATH"
elif ! command -v z3 >/dev/null; then
  if [[ $bootstrap == true ]]; then
    nix_install z3 /tmp/sail-z3
    export PATH="/tmp/sail-z3/bin:$PATH"
  else
    echo 'Sail needs z3 on PATH. Install z3 or pass --bootstrap.' >&2
    exit 1
  fi
fi

if ! veir=$(find_bin "${VEIR_BIN:-}" /tmp/veir-tools/.lake/build/bin/veir-interpret veir-interpret); then
  if [[ $bootstrap == true && -z ${VEIR_BIN:-} ]]; then
    require_command git 'Install Git or set VEIR_BIN to a pre-installed pinned VeIR interpreter.'
    if [[ ! -d /tmp/veir-tools/.git ]]; then
      git clone https://github.com/opencompl/veir.git /tmp/veir-tools
    fi
    git -C /tmp/veir-tools checkout --detach "$veir_pin"
    (cd /tmp/veir-tools && lake build veir-interpret)
    veir=/tmp/veir-tools/.lake/build/bin/veir-interpret
  else
    echo 'veir-interpret required. Set VEIR_BIN or pass --bootstrap.' >&2
    exit 1
  fi
fi
if [[ $veir == /tmp/veir-tools/.lake/build/bin/veir-interpret ]]; then
  require_command git 'Git is needed to verify the VeIR checkout pin.'
  test "$(git -C /tmp/veir-tools rev-parse HEAD)" = "$veir_pin"
fi
sail=$(realpath "$sail")
veir=$(realpath "$veir")
cc=$(command -v "${CC:-gcc}")

(cd "$here/fixtures" && sha256sum --check SHA256SUMS)
if [[ $bootstrap == true ]]; then
  elan toolchain install "$(cat "$repo/lean-toolchain")"
fi
cd "$here"
lake build --wfail bnil-varint +Silmaril.Machine.BNIL.Thms
for source in "$repo"/Silmaril/Machine/BNIL/*.lean; do
  lake env lean -DautoImplicit=false -DwarningAsError=true "$source"
done
out=$(mktemp -d "${BNIL_ARTIFACT_DIR:-${TMPDIR:-/tmp}}/bnil-varint.XXXXXXXX")
if [[ -z ${BNIL_ARTIFACT_DIR:-} ]]; then
  trap 'rm -rf "$out"' EXIT
else
  printf 'Replay artifacts at %s\n' "$out"
fi
.lake/build/bin/bnil-varint "$here/fixtures/varint.json" "$out"
python3 -B "$here/replay.py" "$out" "$sail" "$veir" --cc "$cc" --jobs "${BNIL_JOBS:-12}"
