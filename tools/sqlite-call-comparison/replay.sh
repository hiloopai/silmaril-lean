#!/usr/bin/env bash
# Rebuild the measured profiles and write reviewable JSON and byte evidence.
set -euo pipefail
if [[ $# != 1 ]]; then
    echo "usage: $0 NEW_OUTPUT_DIRECTORY" >&2
    exit 2
fi
export LC_ALL=C TZ=UTC
tool=$(cd "$(dirname "$0")" && pwd)
root=$(git -C "$tool" rev-parse --show-toplevel)
out=$(realpath -m "$1")
mkdir "$out"
scratch=$(mktemp -d)
trap 'rm -rf "$scratch"' EXIT

atlas_revision=469b0ef47fab1da1f0aedfa3659609aaac90bd82
elf_revision=1e329d84910e3792fea6ecee31d99d7bc68320d7
preset_revision=0bd8f62ac2fd1157f144af5cf0f80082e9009868
c_exporter_revision=30932cabb6cf16fca40e010039c1c61a1a2fe838
upstream=https://github.com/hiloopai/silmaril-lean.git
stage() {
    local revision=$1 path=$2 destination=$3
    if ! git -C "$root" cat-file -e "$revision^{commit}" 2>/dev/null; then
        git -C "$root" fetch --no-tags "$upstream" "$revision"
    fi
    mkdir "$destination"
    git -C "$root" archive "$revision" "$path" | tar -xf - -C "$destination"
}
stage "$atlas_revision" reports/sqlite/atlas "$scratch/atlas"
stage "$elf_revision" tools/sqlite-call-graph "$scratch/elf"
stage "$preset_revision" tools/sqlite-call-components "$scratch/preset"
stage "$c_exporter_revision" tools/c-call-graph "$scratch/c-exporter"

atlas="$scratch/atlas/reports/sqlite/atlas"
exporter="$scratch/elf/tools/sqlite-call-graph"
preset="$scratch/preset/tools/sqlite-call-components/sqlite_profile.py"
LIBCLANG_PATH="${LIBCLANG_PATH:-/usr/lib/llvm-19/lib}" \
    cargo +1.85.1 build --release --locked --manifest-path "$atlas/Cargo.toml"
(cd "$exporter" && cargo build --release --locked)

wrapper="$scratch/wrapper"
mkdir -p "$wrapper/src"
cp "$exporter"/{Cargo.lock,Cargo.toml,rust-toolchain.toml} "$wrapper"
cp "$exporter"/src/{elf.rs,graph.rs,inventory.rs} "$wrapper/src/"
cp "$tool/inventory_main.rs" "$wrapper/src/main.rs"
rust_exporter="$exporter/target/release/sqlite-call-graph"

docker build --network host --platform linux/amd64 \
    --secret id=bootstrap_ca,src="${SQLITE_COMPARISON_CA:-/etc/ssl/certs/ca-certificates.crt}" \
    -t sqlite-call-corpus-snapshot "$tool"

profiles=(
    '3.54.1 3540100 2026 0a9c8e34352dad46006aa82836d5383bff9dc6bc9ce5a60553c05aa30e6ad1f9'
    '3.50.4 3500400 2025 1d3049dd0f830a025a53105fc79fd2ab9431aea99e137809d064d8ee8356b032'
    '3.46.1 3460100 2024 77823cb110929c2bcb0f5d48e4833b5c59a8a6e40cdea3936b99e199dbbe5784'
)
corpus_dir() {
    if [[ $1 == 3.54.1 ]]; then
        printf '%s\n' "$root/corpus/elf/sqlite/x86_64"
    else
        printf '%s\n' "$root/corpus/variants/sqlite/$1/default/x86_64/O2/unstripped"
    fi
}

build_profile() {
    local version=$1 code=$2 year=$3 archive_hash=$4 stem pinned
    stem="sqlite-amalgamation-$code"
    pinned=$(corpus_dir "$version")
    mkdir "$scratch/$version"
    curl --fail --location --silent --show-error --retry 3 \
        --output "$scratch/$stem.zip" "https://sqlite.org/$year/$stem.zip"
    (cd "$scratch"; sha256sum --check <<< "$archive_hash  $stem.zip"; unzip -q "$stem.zip")
    if [[ $version == 3.54.1 ]]; then
        for filename in sqlite3.c sqlite3.h; do
            cmp "$scratch/$stem/$filename" "$root/corpus/sqlite/upstream/$stem/$filename"
        done
    fi
    docker run --network host --rm --platform linux/amd64 \
        -v "$scratch/$stem:/source:ro" -v "$pinned:/pinned:ro" \
        -v "$scratch/$version:/output" -v "$atlas/target/release:/atlas:ro" \
        -v "$scratch/c-exporter/tools/c-call-graph:/c-exporter:ro" \
        -v "$tool:/tool:ro" sqlite-call-corpus-snapshot bash /tool/build-inputs.sh "$stem"
}

pids=()
for profile in "${profiles[@]}"; do
    read -r version code year archive_hash <<< "$profile"
    build_profile "$version" "$code" "$year" "$archive_hash" &
    pids+=("$!")
done
failed=0
for pid in "${pids[@]}"; do
    wait "$pid" || failed=1
done
if (( failed )); then exit 1; fi

compare_profile() {
    local version=$1 code=$2 archive_hash=$3 compiler=$4
    local inputs="$scratch/$version" destination="$out/$version/$compiler-o2"
    local pinned elf debug graph evidence sample_profile=$compiler
    local flags=()
    if [[ ${5:-} == --modular ]]; then
        destination="$destination-modular"
        flags=(--modular)
        sample_profile=clang-modular
    fi
    pinned=$(corpus_dir "$version")
    graph="$inputs/$compiler-graph.json"
    evidence="$inputs/$compiler-evidence.json"
    if [[ $compiler == gcc ]]; then
        elf="$pinned/libsqlite3.so"
        debug="$inputs/gcc-dwarf.so"
    else
        elf="$inputs/clang.so"
        debug="$elf"
    fi
    if [[ $version == 3.54.1 && $compiler == gcc ]]; then
        "$rust_exporter" "$elf" "$inputs/pinned-export"
        graph="$inputs/pinned-export/inventory.json"
        evidence="$inputs/pinned-export/inventory-evidence.json"
    elif [[ ${#flags[@]} == 0 ]]; then
        (cd "$wrapper"
            SQLITE_COMPARISON_ELF_SHA256=$(sha256sum "$elf" | cut -d ' ' -f 1) \
                SQLITE_COMPARISON_SCOPE="sqlite-$version-$compiler-o2-symbol-and-linker-regions/v1" \
                cargo build --release --locked
        )
        "$wrapper/target/release/sqlite-call-graph" "$elf" "$graph" "$evidence"
    fi
    python3 -B "$tool/compare.py" --release "$version" --compiler "$compiler" \
        --archive-sha256 "$archive_hash" --work "$inputs" \
        --source "$scratch/sqlite-amalgamation-$code" --elf "$elf" --debug "$debug" \
        --graph "$graph" --evidence "$evidence" --preset "$preset" --output "$destination" \
        --receipt "$pinned/receipt.json" "${flags[@]}"
    python3 -B "$tool/check_samples.py" "$version" "$sample_profile" "$destination" \
        "$scratch/sqlite-amalgamation-$code/sqlite3.c" "$elf" "$debug"
    gzip -n "$destination/comparison.json"
    if [[ ${#flags[@]} != 0 ]]; then
        cp "$inputs/c-capture/capture.json" "$destination/"
        for filename in translation-unit.i macro-history.json macros.txt; do
            gzip -nc "$inputs/c-capture/$filename" > "$destination/$filename.gz"
        done
        for filename in graph.value.json graph.evidence.json; do
            gzip -nc "$inputs/c-graph/$filename" > "$destination/source-$filename.gz"
        done
    else
        gzip -nc "$graph" > "$destination/graph.value.json.gz"
        gzip -nc "$evidence" > "$destination/inventory-evidence.json.gz"
    fi
    if [[ $compiler == clang && ${#flags[@]} == 0 ]]; then
        gzip -nc "$elf" > "$destination/libsqlite3.so.gz"
    fi
}

for profile in "${profiles[@]}"; do
    read -r version code year archive_hash <<< "$profile"
    mkdir -p "$out/$version/frontend"
    cp "$scratch/$version"/{*.includes.sha256,*argv.txt,packages.tsv,source.sha256} "$out/$version/frontend/"
    compare_profile "$version" "$code" "$archive_hash" gcc
    if [[ $version == 3.54.1 ]]; then
        cp "$scratch/$version/gcc-libclang-probe.json" "$out/$version/frontend/"
        compare_profile "$version" "$code" "$archive_hash" clang
        compare_profile "$version" "$code" "$archive_hash" clang --modular
    fi
done
cat > "$out/input-revisions.json" <<REVISIONS
{
  "atlas": "$atlas_revision",
  "elf_exporter": "$elf_revision",
  "component_preset": "$preset_revision",
  "c_exporter": "$c_exporter_revision"
}
REVISIONS
(cd "$out"; find . -type f ! -name SHA256SUMS -print0 | sort -z | xargs -0 sha256sum) > "$out/SHA256SUMS"
