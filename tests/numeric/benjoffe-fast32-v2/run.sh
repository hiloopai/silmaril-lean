#!/usr/bin/env bash
# Compile the exact header for A and scratch selections of the two configured profiles.
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
pin=e35f46b8e1a2d35433dc1b84f2ea02d9166b1602
upstream=https://raw.githubusercontent.com/benjoffe/fast-date-benchmarks/$pin
mkdir -p "$work/source/algorithms" "$work/source/eaf"
cd "$work/source"
header=algorithms/benjoffe_fast32_v2.hpp
curl -fsSL "$upstream/$header" -o "$header"
curl -fsSL "$upstream/eaf/date.hpp" -o eaf/date.hpp
curl -fsSL "$upstream/eaf/common.hpp" -o eaf/common.hpp
sha256sum --check --status <<'SUMS'
af84edbd079b8156266a530622c97da31fb628ee00baabd1cef00a710456695d  algorithms/benjoffe_fast32_v2.hpp
78dab52f61f7a53dc6b41849d5397971b3c4f508e1da06990f83cb694d7ffd10  eaf/date.hpp
e958e54b8a1ab1830b9f54480d01a96c29cd069524981f0b692c0bca90f3e636  eaf/common.hpp
SUMS

printf 'profile\tcompare_bits\tepoch_day\tobserved_ymd\tcivil_day_delta\n'
for profile in 1 2 3; do
  case "$profile" in
    1) scale=8; eras=4331 ;;
    2) scale=16; eras=3991 ;;
    3) scale=12; eras=4022 ;;
  esac
  overlay="$work/profile-$profile"
  mkdir -p "$overlay/algorithms"
  if [[ "$profile" == 1 ]]; then
    cp "$header" "$overlay/$header"
  else
    sed -e "s/^  static int32_t constexpr SCALE = 8;/  static int32_t constexpr SCALE = $scale;/" \
        -e "s/^  static uint32_t constexpr ERAS = 4331;/  static uint32_t constexpr ERAS = $eras;/" \
        "$header" > "$overlay/$header"
  fi
  for width in 32 64; do
    flags=()
    if [[ "$width" == 64 ]]; then flags+=(-DFORCE_CMP64); fi
    "${CXX:-g++}" -std=c++20 -O2 -Wall -Wextra -Werror \
      -fsanitize=undefined -fno-sanitize-recover=undefined -DPROFILE="$profile" \
      "${flags[@]}" -I "$overlay" -I "$work/source" "$here/probe.cpp" -o "$work/probe"
    "$work/probe"
  done
done
