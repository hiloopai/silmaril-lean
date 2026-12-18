#!/usr/bin/env bash
# Fixed outputs under a fresh runner temp directory. No shared cache or env file.
set -euo pipefail
exec 1>&2
fail() { echo "$*" >&2; exit 1; }
[[ $# == 1 && $1 == /* ]] || fail "Supply a fresh absolute install directory"
[[ $EUID != 0 ]] || fail "Run setup as an unprivileged user"
[[ $(uname -sm) == "Linux x86_64" ]] || fail "Linux AMD64 required"
: "${JAVA_HOME:?Set JAVA_HOME to JDK 21}"
[[ $("$JAVA_HOME/bin/javac" -version) =~ ^javac\ 21([.]|$) ]] || fail "JDK 21 required"
"$JAVA_HOME/bin/java" -XshowSettings:properties -version 2>&1 |
    grep -E 'java.specification.version = 21$' || fail "Java 21 required"
python3.12 -I -c 'import sys; assert sys.version_info[:2] == (3, 12)'

locks=$(cd "$(dirname "$0")" && pwd)
umask 077
mkdir -- "$1"
cd -- "$1"
export HOME="$PWD" TMPDIR="$PWD" PIP_CONFIG_FILE=/dev/null
unset PYTHONPATH PYTHONHOME
zip=ghidra_12.0_PUBLIC_20251205.zip
curl -q -fsSL --proto '=https' --proto-redir '=https' --retry 2 --max-time 300 \
    "https://github.com/NationalSecurityAgency/ghidra/releases/download/Ghidra_12.0_build/$zip" -o "$zip"
echo "af43e8cfb2fa4490cf6020c3a2bde25c159d83f45236a0542688a024e8fc1941  $zip" | sha256sum -c -
unzip -q "$zip"
rm "$zip"

for env in pv vp; do
    python3.12 -I -m venv "$env"
    pip=("$env/bin/python" -I -m pip --isolated --disable-pip-version-check --no-cache-dir --retries 2)
    "${pip[@]}" install --require-hashes --no-deps --only-binary=:all: -r "$locks/ci-$env.txt"
    if [[ $env == pv ]]; then
        # angr requires mulpyplexer, published only as source. Use the pinned
        # setuptools and wheel above, without resolving any build dependencies.
        "${pip[@]}" install --require-hashes --no-deps --no-index --no-build-isolation -r "$locks/ci-source.txt"
    fi
    "${pip[@]}" check
done
