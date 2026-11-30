#!/usr/bin/env bash
set -euo pipefail
test_dir=$(cd -- "$(dirname -- "${BASH_SOURCE[0]}")" && pwd)
tmp=$(mktemp -d)
trap 'rm -rf -- "$tmp"' EXIT
cd "$tmp"

pin=e35f46b8e1a2d35433dc1b84f2ea02d9166b1602
mkdir algorithms eaf
while read -r hash file; do
  curl -fsSL "https://raw.githubusercontent.com/benjoffe/fast-date-benchmarks/$pin/$file" -o "$file"
  sha256sum -c <<< "$hash  $file"
done <<'SOURCES'
f92f7a84b89b8c547870af2ecbd9485b5570efe99c0e7d07e023386d2446b315 algorithms/boost.hpp
e7f754aa2aac8490fd2ff86ce7c446198748ec3aea12417053ce7a135c801c47 algorithms/boost_benjoffe_1.hpp
c79e9d13c59ef3868cd421ebd33c64ea27963cb7fdc8512348ad806cf35401c1 algorithms/boost_benjoffe_2.hpp
e958e54b8a1ab1830b9f54480d01a96c29cd069524981f0b692c0bca90f3e636 eaf/common.hpp
78dab52f61f7a53dc6b41849d5397971b3c4f508e1da06990f83cb694d7ffd10 eaf/date.hpp
SOURCES

"${CXX:-clang++}" -std=c++20 -O2 -Wall -Wextra -Werror -fsanitize=undefined \
  -fno-sanitize-recover=undefined -I "$tmp" "$@" "$test_dir/replay.cpp" -o replay
runner=()
if [[ -n ${REPLAY_RUNNER:-} ]]; then
  runner=("$REPLAY_RUNNER")
fi
"${runner[@]}" ./replay
while read -r operation input month; do
  if "${runner[@]}" ./replay "$operation" "$input" "$month" > probe.log 2>&1 ||
      ! rg -q 'runtime error: signed integer overflow' probe.log; then
    cat probe.log >&2
    echo "Expected signed overflow for $operation $input $month" >&2
    exit 1
  fi
  printf '%s %s %s: %s\n' "$operation" "$input" "$month" "$(cat probe.log)"
done <<'PROBES'
decode1 2145011016 0
decode2 2145011016 0
decode2 2147451604 0
encode1 2147478848 3
encode2 2147478848 3
encode1 -2147483648 15
encode2 -2147483648 15
PROBES
