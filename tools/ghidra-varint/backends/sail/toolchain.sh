# Sourced by both entry points. Verify and unpack the release afresh, including
# its bundled Z3, Sail plugins, prelude and C runtime.
cache=${XDG_CACHE_HOME:-$HOME/.cache}/ghidra-varint
arch=$(uname -s)-$(uname -m)
case "$arch" in
    Linux-x86_64) digest=8d7cd75624ece407d7001ad32905a13ae111d5cc1a055404f21510e113207e3f ;;
    Linux-aarch64) digest=bdb1d68ca6b3a9eb74c409e42e54f71e77418debe3376dabdaabf3b6cd2bcf2d ;;
    *) echo "Unsupported Sail release platform $arch" >&2; exit 1 ;;
esac
mkdir -p "$cache"
archive="$cache/sail-0.20.3-$arch.tar.gz"
if [[ ! -f "$archive" ]]; then
    url=https://github.com/rems-project/sail/releases/download/0.20.3-binary
    curl --fail --location --silent --show-error "$url/sail-$arch.tar.gz" -o "$tmp/sail.tar.gz"
    echo "$digest  $tmp/sail.tar.gz" | sha256sum --check --quiet
    mv "$tmp/sail.tar.gz" "$archive"
fi
echo "$digest  $archive" | sha256sum --check --quiet
tar -xzf "$archive" -C "$tmp"
export PATH="$tmp/sail/bin:$PATH"
export SAIL_DIR="$tmp/sail/share/sail"
