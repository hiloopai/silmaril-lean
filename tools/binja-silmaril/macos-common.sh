# Shared by the macOS entry points. They enable Bash strict mode.

silmaril_macos_only() {
    if [[ "$(uname -s)" != Darwin ]]; then
        printf 'Silmaril: this script requires macOS (Darwin).\n' >&2
        exit 1
    fi
}

silmaril_macos_paths() {
    plugin_dir="$(cd -P -- "$(dirname -- "${BASH_SOURCE[0]}")" && pwd)"
    repo_dir="$(cd -P -- "$plugin_dir/../.." && pwd)"
    exporter="$repo_dir/.lake/build/bin/silmaril-parse"
    python3_bin="$(command -v python3)" || silmaril_die "Install Python 3.9 or later and put python3 on PATH."
    "$python3_bin" -c 'import sys; sys.exit(sys.version_info < (3, 9))' ||
        silmaril_die "Python 3.9 or later is required by the setup scripts."
}

silmaril_die() {
    printf 'Silmaril: %s\n' "$*" >&2
    exit 1
}

silmaril_helper() {
    PYTHONPATH="$plugin_dir${PYTHONPATH:+:$PYTHONPATH}" "$python3_bin" -m silmaril_bn.macos_setup "$@"
}

silmaril_require_exporter() {
    [[ -f "$exporter" && -x "$exporter" ]] ||
        silmaril_die "No executable at $exporter. Run ./tools/binja-silmaril/setup-macos.sh from the checkout."
}

silmaril_install_python_api() {
    local installer="$app/Contents/Resources/scripts/install_api.py"
    local resources="$app/Contents/Resources/python"
    if "$python3_bin" -c '
import sys
from pathlib import Path
import binaryninja
sys.exit(not Path(binaryninja.__file__).resolve().is_relative_to(Path(sys.argv[1]).resolve()))
' "$resources" >/dev/null 2>&1; then
        printf 'Binary Ninja Python API is already installed for %s\n' "$python3_bin"
        return
    fi
    [[ -f "$installer" ]] || silmaril_die "Bundled Python API installer missing at $installer"
    "$python3_bin" "$installer" --silent ||
        silmaril_die "Binary Ninja API installation failed for $python3_bin. Check the installer output and retry."
}

silmaril_probe_headless() {
    local resources="$app/Contents/Resources/python"
    local probe='import binaryninja as bn; print(bn.core_version(), bn.__file__)'
    local active="" bundled=""
    bn_python_path=""
    active="$("$python3_bin" -c "$probe" 2>/dev/null)" || active=""
    if [[ -d "$resources" ]]; then
        bundled="$(PYTHONPATH="$resources${PYTHONPATH:+:$PYTHONPATH}" "$python3_bin" -c "$probe" 2>/dev/null)" ||
            bundled=""
    fi
    if [[ -n "$bundled" && "$bundled" != "$active" ]]; then
        bn_python_path="$resources"
        printf 'Binary Ninja Python API from application bundle: %s\n' "$bundled"
    elif [[ -n "$active" ]]; then
        printf 'Binary Ninja Python API from python3: %s\n' "$active"
    else
        return 1
    fi
}

silmaril_write_bndb() {
    if [[ -n "$bn_python_path" ]]; then
        PYTHONPATH="$bn_python_path${PYTHONPATH:+:$PYTHONPATH}" "$python3_bin" "$plugin_dir/annotate_bndb.py" "$@"
    else
        "$python3_bin" "$plugin_dir/annotate_bndb.py" "$@"
    fi
}
