#!/usr/bin/env bash
# Build in an empty directory outside the checkout. Never use a warm SMT cache.
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
work=${1:?pass the path of a new build directory}
mkdir "$work"
cd "$work"

fetch() {
  local url=$1 sha=$2 name=$3
  if [[ -n ${ORACLE_ARCHIVES:-} ]]; then
    cp "$ORACLE_ARCHIVES/$name" "$name"
  else
    curl --fail --silent --show-error --location --retry 3 "$url" -o "$name"
  fi
  echo "$sha  $name" | sha256sum --check
}

rev=0c6c023dccc7c20d8d9dbfc481f01d9bb49d62bf
fetch "https://codeload.github.com/rems-project/sail-x86-from-acl2/tar.gz/$rev" \
  3b4df2a26433915a8b8789cd7f4240dda82835a6bad7b8d118535e2557d0c6f6 x86.tar.gz
fetch https://github.com/rems-project/sail/releases/download/0.20.3-binary/sail-Linux-x86_64.tar.gz \
  8d7cd75624ece407d7001ad32905a13ae111d5cc1a055404f21510e113207e3f sail-Linux-x86_64.tar.gz
tar xzf x86.tar.gz --strip-components=1 "sail-x86-from-acl2-$rev/model"
tar xzf sail-Linux-x86_64.tar.gz
unset SAIL_DIR SAIL_PLUGIN_DIR
export PATH="$PWD/sail/bin:$PATH"
lib="$PWD/sail/share/sail/lib"
sail --version
z3 --version

cd model
# Keep rb's checks, address calculation, iteration and byte assembly.
sed -i '/^val rb :/i val oracle_read = impure {c : "oracle_read"} : (bits(52), string) -> bits(8)' prelude.sail
sed -i 's/= memi(phys_addr)$/= { let byte = oracle_read(phys_addr, access_kind); log_memory_read(phys_addr, 1, byte); byte }/' prelude.sail
sail -c --c-no-main -o oracle prelude.sail register_types.sail registers.sail \
  register_accessors.sail opcode_ext.sail memory_accessors.sail init.sail config.sail \
  logging.sail step.sail main.sail 2>../sail.log || { tail -30 ../sail.log; exit 1; }
sha256sum --check "$here/generated.sha256"
gcc -O0 -include "$here/read.h" -I"$lib" -c oracle.c
gcc -Wall -Werror -I. -I"$lib" -c "$here/run.c"
gcc oracle.o run.o "$lib"/*.c -I"$lib" -lgmp -lz \
  -Wl,--wrap=platform_read_mem,--wrap=platform_write_mem_ea,--wrap=platform_write_mem -o run
python3 "$here/test_run.py" ./run
