#!/usr/bin/env bash
set -euo pipefail

source "$(dirname -- "${BASH_SOURCE[0]}")/macos-common.sh"
silmaril_macos_only

usage() {
    cat <<'USAGE'
Usage: setup-macos.sh [options]
  --skip-build          Use the existing .lake/build/bin/silmaril-parse
  --install-python-api  Install Binary Ninja's API for the active python3
  --open                Open the annotated demo database or the demo input
  --app PATH            Choose a Binary Ninja.app bundle
  --bn-user-dir PATH    Choose the Binary Ninja user folder
  --force               Back up and replace an existing silmaril plugin directory
  --uninstall           Remove the plugin symlink and its exporter setting
  --help                Show this help
USAGE
}

skip_build=false
install_api=false
open_demo=false
force=false
uninstall=false
app_override=""
bn_user_dir="${BN_USER_DIRECTORY:-$HOME/Library/Application Support/Binary Ninja}"
while (($#)); do
    case "$1" in
        --skip-build) skip_build=true ;;
        --install-python-api) install_api=true ;;
        --open) open_demo=true ;;
        --force) force=true ;;
        --uninstall) uninstall=true ;;
        --help) usage; exit 0 ;;
        --app|--bn-user-dir)
            [[ $# -ge 2 && -n "$2" && "$2" != --* ]] || silmaril_die "$1 requires a path."
            if [[ "$1" == --app ]]; then app_override="$2"; else bn_user_dir="$2"; fi
            shift
            ;;
        *) silmaril_die "Unknown option $1. See --help." ;;
    esac
    shift
done

silmaril_macos_paths
bn_user_dir="$("$python3_bin" -c 'from pathlib import Path; import sys; print(Path(sys.argv[1]).expanduser().resolve())' "$bn_user_dir")"
if "$uninstall"; then
    silmaril_helper uninstall "$bn_user_dir"
    printf 'Silmaril setup removed from %s. Restart Binary Ninja if it is running.\n' "$bn_user_dir"
    exit 0
fi

app="$(silmaril_helper app "$app_override")"
silmaril_helper version "$app"
if ! "$skip_build"; then
    if [[ -d "$HOME/.elan/bin" ]]; then
        export PATH="$HOME/.elan/bin:$PATH"
    fi
    command -v lake >/dev/null || silmaril_die "Install elan so lake can use the toolchain pinned in lean-toolchain."
    (cd "$repo_dir" && lake build --wfail silmaril-parse)
fi
silmaril_require_exporter

if "$force"; then
    silmaril_helper install "$bn_user_dir" "$plugin_dir" "$exporter" --force
else
    silmaril_helper install "$bn_user_dir" "$plugin_dir" "$exporter"
fi
(cd "$repo_dir" && "$python3_bin" -m unittest discover -s tests/tools/binja-silmaril -v)

demo_dir="$(silmaril_helper demo-dir)"
fixtures=("$repo_dir/tools/binja-silmaril/fixtures/sample.eml")
elf_fixture="$repo_dir/examples/dyn/pinned/hello-gcc"
if [[ -f "$elf_fixture" ]]; then fixtures=("$elf_fixture" "${fixtures[@]}"); fi

export BN_USER_DIRECTORY="$bn_user_dir"
if "$install_api"; then
    silmaril_install_python_api
fi
headless=false
if silmaril_probe_headless; then
    headless=true
    # Stage each database so an unsuccessful run keeps the last working demo.
    staging="$(mktemp -d "$demo_dir/.headless.XXXXXXXX")"
    trap 'rm -rf -- "$staging"' EXIT
fi

open_target=""
for fixture in "${fixtures[@]}"; do
    name="${fixture##*/}"
    sidecar="$demo_dir/$name.parse-tree.json"
    silmaril_helper parse "$exporter" "$fixture" "$sidecar"
    target="$fixture"
    if "$headless"; then
        silmaril_write_bndb "$fixture" --json "$sidecar" --out "$staging/$name.bndb"
        [[ -s "$staging/$name.bndb" ]] || silmaril_die "Binary Ninja did not create $name.bndb."
        target="$demo_dir/$name.bndb"
        "$python3_bin" -c 'import os, sys; os.replace(sys.argv[1], sys.argv[2])' "$staging/$name.bndb" "$target"
        printf 'Headless smoke test wrote %s\n' "$target"
    fi
    if [[ -z "$open_target" ]]; then open_target="$target"; fi
    printf 'Sidecar: %s\n' "$sidecar"
done
if ! "$headless"; then
    printf 'GUI setup is complete. To wire python3 for headless use, rerun with --skip-build --install-python-api.\n'
fi

printf '\nPlugin: %s\nParser: %s\n' "$bn_user_dir/plugins/silmaril" "$exporter"
printf 'Restart Binary Ninja if it is running. Open an ELF or .eml, then choose Plugins → Silmaril → Run Silmaril Parser on Current File.\n'
if "$open_demo"; then
    open -a "$app" "$open_target"
fi
