#!/usr/bin/env bash
set -euo pipefail

source "$(dirname -- "${BASH_SOURCE[0]}")/macos-common.sh"
silmaril_macos_only

usage() {
    printf 'Usage: %s FILE [--json SIDECAR.json] [--out FILE.bndb]\n' "${0##*/}"
}

if [[ "${1:-}" == --help ]]; then usage; exit 0; fi
if (($# == 0)); then usage >&2; exit 1; fi
binary="$1"
shift
sidecar=""
out=""
while (($#)); do
    case "$1" in
        --json|--out)
            [[ $# -ge 2 && -n "$2" && "$2" != --* ]] || silmaril_die "$1 requires a path."
            if [[ "$1" == --json ]]; then sidecar="$2"; else out="$2"; fi
            shift
            ;;
        *) silmaril_die "Unknown option $1. See --help." ;;
    esac
    shift
done

silmaril_macos_paths
[[ -f "$binary" ]] || silmaril_die "Input file not found at $binary"
if [[ -n "$sidecar" && ! -f "$sidecar" ]]; then silmaril_die "Sidecar not found at $sidecar"; fi
if [[ -n "$out" && "$out" != *.bndb ]]; then silmaril_die "--out must end in .bndb."; fi
if [[ -n "$out" && ( -e "$out" || -L "$out" ) ]]; then silmaril_die "Output already exists at $out"; fi
# Pass absolute document paths to macOS open so a filename cannot be parsed as an option.
[[ "$binary" = /* ]] || binary="$PWD/$binary"
if [[ -n "$out" && "$out" != /* ]]; then out="$PWD/$out"; fi

app="$(silmaril_helper app)"
headless=false
if silmaril_probe_headless; then headless=true; fi
case "$binary" in
    *.[eE][mM][lL])
        if [[ "$headless" = false && -z "$sidecar" && -z "$out" ]]; then
            open -a "$app" "$binary"
            exit 0
        fi
        ;;
esac
if [[ -z "$out" && ( -z "$sidecar" || "$headless" = true ) ]]; then
    output_dir="$(mktemp -d "${TMPDIR:-/tmp}/silmaril-binja.XXXXXXXX")"
    out="$output_dir/${binary##*/}.bndb"
fi
if [[ -z "$sidecar" ]]; then
    silmaril_require_exporter
    sidecar="${out%.bndb}.parse-tree.json"
    [[ ! -e "$sidecar" && ! -L "$sidecar" ]] || silmaril_die "Sidecar already exists at $sidecar"
    silmaril_helper parse "$exporter" "$binary" "$sidecar"
fi

if "$headless"; then
    mkdir -p -- "$(dirname -- "$out")"
    silmaril_write_bndb "$binary" --json "$sidecar" --out "$out"
    [[ -s "$out" ]] || silmaril_die "Binary Ninja did not create $out"
    open -a "$app" "$out"
else
    [[ "$sidecar" = /* ]] || sidecar="$PWD/$sidecar"
    printf 'Open Plugins → Silmaril → Load Silmaril JSON Sidecar... and select\n%s\n' "$sidecar"
    open -a "$app" "$binary"
fi
