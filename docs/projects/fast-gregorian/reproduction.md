# Fast date source probes

These are reproducible differential probes against pinned source. The reference
counts days from Gregorian 1970-01-01 using January starts and month lengths.
It uses astronomical years. The probes cover selected guards, one complete
400-year era, and seeded samples. The arithmetic branches selected via the
preprocessor run on x86-64. Native ARM code generation and universal Lean
correctness remain open.

## Observed boundaries

Inputs are signed Unix epoch days unless labeled otherwise. Dates are signed
`(year, month, day)` tuples. The error is the encoded day of a valid
observed tuple minus its input day. `Invalid` gives a defined tuple that fails
Gregorian validity. `Undefined` identifies a source expression that cannot run
on the stated C++ profile.

| Pinned profile | Input | Reference | Observed | Civil-day error |
|---|---:|---|---|---:|
| Wide64, both arithmetic branches | −690527216974165 | (−1890599303900, 2, 28) | (−1890599303900, 2, 29) | Invalid |
| Wide64, both branches | −690527216974164 | (−1890599303900, 3, 1) | Same | 0 |
| Wide64, both branches | 690527217032721 | (1890599308000, 2, 29) | Same | 0 |
| Wide64, both branches | 690527217032722 | (1890599308000, 3, 1) | (853526005011, 10, 22) | −378783245866726 |
| Linked Int32-input fast64 header, x64 | −2147483648 | (−5877641, 6, 23) | (5881580, 7, 12) | 4294967296 |
| Linked Int32-input fast64 header, x64 | −2147476477 | (−5877621, 2, 9) | (5881600, 2, 29) | 4294967296 |
| Linked Int32-input fast64 header, x64 | −2147476476 | (−5877621, 2, 10) | Same | 0 |
| Article 1 narrow | −12699423 | (−32800, 2, 29) | (−32740, 7, 12) | 22049 |
| Article 1 narrow | 1061020353 | (2906945, 1, 22) | Same | 0 |
| Article 1 narrow | 1061020354 | (2906945, 1, 23) | (−32800, 3, 1) | −1073719776 |
| Article 2 default, L1, and fixed v1 wide | −2147483648 | (−5877641, 6, 23) | Same | 0 |
| Article 2 default, L1, and fixed v1 wide | 2147483647 | (5881580, 7, 11) | Same | 0 |
| Pre-fix v1 wide | −2147468786 | (−5877600, 3, 1) | (−5877842, 9, 14) | −88192 |
| Desktop v1 | −1062459329 | (−2906945, 2, 28) | (−2906946, 49166, 28) | Invalid |
| Desktop v1 | 11260486 | (32800, 3, 1) | (32558, 9, 14) | −88192 |
| v2 option A | −104612200 | (−284449, 7, 12) | (−284449, 7, 11) | −1 |
| v2 option A | 103173367 | (284449, 1, 31) | (284449, 2, 1) | +1 |
| v2 option B | −580697040 | (−1587925, 7, 4) | (−1587925, 7, 3) | −1 |
| v2 option B | 579192476 | (1587745, 2, 20) | (1587745, 2, 21) | +1 |
| v2 option C | −559287962 | (−1529309, 7, 28) | (−1529309, 7, 27) | −1 |
| v2 option C | 557741033 | (1529013, 1, 31) | (1529013, 2, 1) | +1 |
| LLVM libc extracted update | −719529 | (−1, 12, 31) | (−1, 12, 30) | −1 |
| LLVM libc extracted update | −719469 | (0, 2, 29) | (0, 2, 28) | −1 |
| Boost benchmark wrapper | 2147483647 | (5881580, 7, 11) | Signed addition overflows before conversion | Undefined |
| Ordinal draft, common year | 1900 ordinal 59 | (1900, 2, 28) | (1900, 2, 30) | Invalid |
| Ordinal draft, leap year | 2000 ordinal 60 | (2000, 2, 29) | (2000, 2, 30) | Invalid |

The two 64-bit branch endpoints use the function in the range-test file. The
small-ERAS header’s difference equals one whole UInt32 modulus at the lower
edge. The range-test function’s upper neighbor wraps an unsigned subtraction.
The lower neighbor crosses the century padding threshold, as detailed in the
[proof plan](README.md#lean-proof-slices-and-dependencies). Option B’s lower
record is the documented inclusive endpoint. The corrected central interval
for the tested C++ profile begins at −580697039. [Source ranges](README.md#joffe-conversion-variants)

## Build the source probes

The recorded run used GCC 14.2.0 on x86-64 with `-std=c++20 -O2` and CPython
3.13.5. Run these shell blocks in sequence in Bash. They download public source
into a temporary directory and require Git, GCC, Python 3, and curl. The
commands validate exact pins and the LLVM source digest. The report’s source
manifest has digests for the other pinned files and articles.

```sh
set -euo pipefail
scratch=$(mktemp -d)
cd "$scratch"
git clone -q --no-checkout https://github.com/benjoffe/fast-date-benchmarks.git benchmarks
git -C benchmarks checkout -q --detach e35f46b8e1a2d35433dc1b84f2ea02d9166b1602

cat > probes.cpp <<'CPP'
#include <climits>
#include <cstdint>
#include <iostream>

#include "algorithms/benjoffe_fast64.hpp"

// Select the alternate arithmetic branch after including the desktop header.
#ifdef TEST_ARM
#define __aarch64__ 1
#endif
#define main upstream_range_main
#include "tests/rangetest_fast_64.cpp"
#undef main

#include "algorithms/benjoffe_article_1.hpp"
#include "algorithms/benjoffe_article_2.hpp"
#include "algorithms/benjoffe_article_2_l1.hpp"
#include "algorithms/benjoffe_fast32_v1.hpp"
#include "algorithms/benjoffe_fast32_v1_wide.hpp"
#include "algorithms/benjoffe_fast32_v2.hpp"
#include "algorithms/benjoffe_ordinal_alternative.hpp"
#include "algorithms/boost.hpp"
#include "algorithms/neri_schneider.hpp"
#include "algorithms/neri_schneider_eras.hpp"

template<class Date>
void print(Date date) {
  std::cout << ' ' << date.year << ',' << date.month << ',' << date.day;
}

int main() {
  int64_t day;
  while (std::cin >> day) {
    print(benjoffe_fast64_wide(day));
    if (INT32_MIN <= day && day <= INT32_MAX) {
      const auto word = static_cast<int32_t>(day);
      print(benjoffe_fast64::to_date(word));
      print(benjoffe_article_1::to_date(word));
      print(benjoffe_article_2::to_date(word));
      print(benjoffe_article_2_l1::to_date(word));
      print(benjoffe_fast32_v1::to_date(word));
      print(benjoffe_fast32_v1_wide::to_date(word));
      print(benjoffe_fast32_v2::to_date(word));
      if (day <= INT32_MAX - 2472632)
        print(boost::to_date(word));
      else
        std::cout << " undefined";
      print(neri_schneider_eras::to_date(word));
      print(neri_schneider::to_date(word));
      print(benjoffe_ordinal_alternative::to_date(word));
    }
    std::cout << '\n';
  }
}
CPP

g++ -std=c++20 -O2 -I benchmarks probes.cpp -o probes
g++ -std=c++20 -O2 -I benchmarks -DTEST_ARM probes.cpp -o probes-arm-formula
```

The next block produces the TSV in scratch space, verifies both 400-year and
seeded suites, and checks the printed ordinal discrepancy. The TSV has one row
per branch, epoch day, and source symbol. The replay declines to evaluate
the Boost wrapper at signed-overflow inputs and reports `undefined` there.

```sh
cat > verify.py <<'PY'
import csv
from datetime import date
from pathlib import Path
import random
import subprocess

INT32_MIN, INT32_MAX = -(1 << 31), (1 << 31) - 1
LOW64, HIGH64 = -690527216974164, 690527217032721
NAMES = (
    "wide64", "header64", "article1", "article2", "article2_l1", "v1",
    "v1_wide", "v2_A", "boost_harness", "neri_eras", "neri", "ordinal_alternative",
)
BRANCHES = (("x86-64", "./probes"), ("ARM-constant-branch-on-x86-64", "./probes-arm-formula"))


def leap(year):
    return year % 4 == 0 and (year % 100 != 0 or year % 400 == 0)


def year_start(year):
    previous = year - 1
    return 365 * previous + previous // 4 - previous // 100 + previous // 400 - 719162


def month_lengths(year):
    return (31, 28 + leap(year), 31, 30, 31, 30, 31, 31, 30, 31, 30, 31)


def civil(day):
    era = (day + 719162) // 146097
    lo, hi = 1 + 400 * era, 401 + 400 * era
    while hi - lo > 1:
        mid = (hi + lo) // 2
        if year_start(mid) <= day:
            lo = mid
        else:
            hi = mid
    ordinal = day - year_start(lo)
    for month, length in enumerate(month_lengths(lo), 1):
        if ordinal < length:
            return lo, month, ordinal + 1
        ordinal -= length
    raise AssertionError(day)


def encode(ymd):
    year, month, day = ymd
    lengths = month_lengths(year)
    if 1 <= month <= 12 and 1 <= day <= lengths[month - 1]:
        return year_start(year) + sum(lengths[:month - 1]) + day - 1
    return None


def results(binary, days):
    output = subprocess.check_output([binary], input="\n".join(map(str, days)), text=True)
    for day, row in zip(days, output.splitlines(), strict=True):
        words = row.split()
        names = NAMES if INT32_MIN <= day <= INT32_MAX else NAMES[:1]
        yield day, dict(zip(names, words, strict=True))


def keydays():
    for day in (
        INT32_MIN, INT32_MAX, -2147476476, -12699422, 1061020353, 1061042401,
        -2472632, LOW64, HIGH64, -106751991167301, 106751991167300,
        103173367, -104612200, 869848022, -869850215, 0,
    ):
        yield from range(day - 2, day + 3)
    for year in (
        -400, -100, -4, -1, 0, 1, 4, 100, 400, 1400, 1582, 1900, 1970,
        2000, 2100, 2400, 9999, -1890599303900, 1890599308000,
    ):
        for month, dom in ((1, 1), (2, 28), (3, 1), (12, 31)):
            day = encode((year, month, dom))
            yield from range(day - 1, day + 2)


def spell(ymd):
    return ",".join(map(str, ymd))


def run():
    boundary = sorted(set(keydays()))
    with Path("calendar-boundary-probes.tsv").open("w", newline="") as handle:
        writer = csv.writer(handle, delimiter="\t", lineterminator="\n")
        writer.writerow(("arithmetic_branch", "epoch_day", "source_symbol",
                         "expected_ymd", "actual_ymd", "civil_day_delta"))
        for branch, binary in BRANCHES:
            for day, actuals in results(binary, boundary):
                for name, actual in actuals.items():
                    if actual == "undefined":
                        delta = "undefined"
                    else:
                        encoded = encode(tuple(map(int, actual.split(","))))
                        delta = encoded - day if encoded is not None else "invalid"
                    writer.writerow((branch, day, name, spell(civil(day)), actual, delta))

    rng = random.Random(20261130)
    era = list(range(year_start(1600), year_start(2000)))
    random_days = [rng.randrange(LOW64, HIGH64 + 1) for _ in range(20000)]
    for branch, binary in BRANCHES:
        comparisons = 0
        for day, actuals in results(binary, era + random_days):
            expected = civil(day)
            if -719162 <= day <= 2932896:
                standard = date.fromordinal(day + 719163)
                assert expected == (standard.year, standard.month, standard.day)
            for name, observed in actuals.items():
                assert observed == spell(expected), (branch, day, name, observed, expected)
                comparisons += 1
        print(branch, len(era), "era days,", len(random_days), "sample days,", comparisons, "equal results")

    for year in (1900, 2000):
        ordinal = 59 + leap(year)
        for cutoff, expected_dom in ((ordinal < 59 + leap(year), 30),
                                     (ordinal <= 59 + leap(year), 28 + leap(year))):
            phase = 32768 - 439 + (0 if cutoff else (1 if leap(year) else 2) * 1071)
            month, remainder = divmod(ordinal * 1071 + phase, 32768)
            assert (month, remainder // 1071 + 1) == (2, expected_dom)


if __name__ == "__main__":
    run()
PY
python3 verify.py
sha256sum calendar-boundary-probes.tsv
```

For the stated host profile the generated boundary table’s SHA-256 is
`0236d23e8de16dd69fe73d50d3356ad3c7bcfffd96e43db6f47eaa1bf3dbd428`.

## 64-bit phase certificate inputs

This arithmetic check evaluates the endpoints of the possible `jul`
range in every residue class modulo 1461. The Lean plan still requires
the interval transport, monotonicity argument, and source width and cast
proofs.

```sh
python3 - <<'PY'
from verify import civil

base = 1 << 64
origin = 690527217032721
max_reverse = 1381054434006885
max_julian = 1381092245993003
century_mul = 505054698555331
year_mul = 50504432782230121
century_error = 4 * base - 146097 * century_mul
year_error = 1461 * year_mul - 4 * base

assert century_error == 13357 and year_error == 317
first_residue_one = (3 * 146097 + 1) // 4
threshold = base // century_error + 1
first_century_failure = first_residue_one + (
    (threshold - first_residue_one + 146096) // 146097
) * 146097
assert first_century_failure == max_reverse + 1
assert 2 * base > century_error * max_reverse
assert max_julian == max_reverse + 4 * max_reverse // 146097
assert year_error * max_julian < base

def output(julian, scale):
    year_back, low = divmod(julian * year_mul, base)
    year = 400 * 4726498270 - 1 - year_back
    part = 24451 * scale * low // base
    early_bump = part < 3952 * scale
    shift = 5980 if scale == 32 and early_bump else 30556
    packed = ((year % 4) * 16 + shift) * scale - part
    month, residual = divmod(packed, 2048 * scale)
    bump = early_bump if scale == 32 else month > 12
    day = (8619973866219416 * (32 // scale) * residual) // base + 1
    return year % 4, bump, month, month - (12 if scale == 1 and bump else 0), day

for scale in (32, 1):
    for residue in range(1461):
        upper = residue + (max_julian - residue) // 1461 * 1461
        lower_fields = output(residue, scale)
        assert lower_fields == output(upper, scale), (scale, residue)
        assert lower_fields[-2:] == civil(origin - residue)[1:], (scale, residue)
    print(f"scale {scale}: 1461 residue endpoint pairs agree")
PY
```

## Contiguous ranges and earlier wide pin

The range search scans away from epoch zero to the first differing day for
each profile. A, B, and C use the respective constants defined or documented
in the v2 header. The desktop v1 run uses the same upstream search and
comparison function. Large scans are optional when checking the short probe
table. Expected first failures are listed above.

```sh
for option in A B C; do
  case $option in
    A) scale=8; eras=4331 ;;
    B) scale=16; eras=3991 ;;
    C) scale=12; eras=4022 ;;
  esac
  mkdir -p "option-$option/algorithms"
  sed -e "s/SCALE = 8;/SCALE = $scale;/" -e "s/ERAS = 4331;/ERAS = $eras;/" \
    benchmarks/algorithms/benjoffe_fast32_v2.hpp > "option-$option/algorithms/benjoffe_fast32_v2.hpp"
  g++ -std=c++20 -O2 -I "option-$option" -I benchmarks \
    benchmarks/tests/rangetest_fast_32.cpp -o "range-$option"
  "./range-$option" | tr '\r' '\n' | awk '/failure at z|Ben Joffe:|Neri-Schneider:|Coverage:/'
done

sed 's/benjoffe_fast32_v2/benjoffe_fast32_v1/g' \
  benchmarks/tests/rangetest_fast_32.cpp > range-v1.cpp
g++ -std=c++20 -O2 -I benchmarks range-v1.cpp -o range-v1
./range-v1 | tr '\r' '\n' | awk '/failure at z|Ben Joffe:|Neri-Schneider:|Coverage:/'

git -C benchmarks show c7be042b8ca875b608ce092e20bd081d3d1e1a53:algorithms/benjoffe_fast32_wide.hpp > old-wide.hpp
cat > old-wide.cpp <<'CPP'
#include <iostream>
#include "old-wide.hpp"
#include "algorithms/benjoffe_fast32_v1_wide.hpp"

int main() {
  for (int day : {-2147468788, -2147468787, -2147468786}) {
    const auto old = benjoffe_fast32_wide::to_date(day);
    const auto fixed = benjoffe_fast32_v1_wide::to_date(day);
    std::cout << day << ' ' << old.year << ',' << old.month << ',' << old.day
              << ' ' << fixed.year << ',' << fixed.month << ',' << fixed.day << '\n';
  }
}
CPP
g++ -std=c++20 -O2 -I benchmarks old-wide.cpp -o old-wide
./old-wide
```

## LLVM signed remainder

The extracted function is unchanged. The harness supplies the nearby LLVM
integer constants and return/assert interfaces for the exercised cases.
UBSan checks those executions on the host. The case with an invalid
intermediate month can be located by evaluating the packed month expression
before LLVM's `LIBC_ASSERT`. The valid wrong dates in the table reach successful
returns.

```sh
curl -fsSL https://raw.githubusercontent.com/llvm/llvm-project/be5ecb9efdb72b90dd713d4bb91c6a0c9322f4ca/libc/src/time/time_utils.cpp -o time_utils.cpp
printf '%s  %s\n' 677e4d5750a36ea85e58d6540a3517e7e88c3fd28edd6fcd3c4422eb03245b15 time_utils.cpp | sha256sum -c -
python3 - <<'PY'
from pathlib import Path

source = Path("time_utils.cpp").read_text()
start = source.index("ErrorOr<void> update_from_seconds")
stop = source.index("\n}\n", start) + 3
header = r"""
#include <cassert>
#include <climits>
#include <cstdint>
#include <ctime>
#include <iostream>
using UInt128 = unsigned __int128;
template <typename T> struct ErrorOr {
  bool ok = true;
  ErrorOr() = default;
  ErrorOr(int) : ok(false) {}
};
namespace cpp { inline int unexpected(int value) { return value; } }
#define TIME_OVERFLOW 1
#define LIBC_ASSERT assert
namespace time_constants {
constexpr int NUMBER_OF_SECONDS_IN_LEAP_YEAR = 366 * 86400;
constexpr int SECONDS_PER_DAY = 86400, SECONDS_PER_HOUR = 3600, SECONDS_PER_MIN = 60;
constexpr int TIME_YEAR_BASE = 1900;
constexpr int CUMULATIVE_DAYS_BEFORE_MONTH[] = {0, 0, 31, 59, 90, 120, 151, 181, 212, 243, 273, 304, 334};
}
namespace time_utils {
bool is_leap_year(int year) { return year % 4 == 0 && (year % 100 != 0 || year % 400 == 0); }
}
"""
driver = r"""
int main() {
  for (int64_t day : {-719529, -719469, -719468, 0}) {
    tm observed{};
    const auto result = update_from_seconds(day * 86400, &observed);
    assert(result.ok);
    std::cout << day << ' ' << observed.tm_year + 1900 << ','
              << observed.tm_mon + 1 << ',' << observed.tm_mday << '\n';
  }
}
"""
Path("llvm-probe.cpp").write_text(header + source[start:stop] + driver)
PY
g++ -std=c++20 -O2 -fsanitize=undefined -fno-sanitize-recover=undefined llvm-probe.cpp -o llvm-probe
./llvm-probe
```

## Generate the weekday variant index

The upstream generated C++ file records the range and epoch of each variant.
This extracts the compact, tab-separated index from the pinned header.

```sh
git clone -q --no-checkout https://github.com/benjoffe/fast-world-calendars.git weekday-upstream
git -C weekday-upstream checkout -q --detach 41eb0be7a1a73cea512241c0a3a776ffe72bf720
python3 - <<'PY' > weekday-variants.tsv
import csv
from pathlib import Path
import re
import sys

lines = Path("weekday-upstream/weekday/algorithms/benjoffe.hpp").read_text().splitlines()
writer = csv.writer(sys.stdout, delimiter="\t", lineterminator="\n")
writer.writerow(("symbol", "line", "input", "output_type", "range", "epoch", "observation"))
count = 0
for index, line in enumerate(lines):
    match = re.fullmatch(r"inline (\w+) (get_weekday_\w+)\((\w+) rd\) \{", line)
    if not match:
        continue
    output_type, symbol, input_type = match.groups()
    fields = {}
    for previous in reversed(lines[:index]):
        if not previous.startswith("// "):
            break
        key, _, value = previous[3:].partition(": ")
        fields[key] = value
    writer.writerow((symbol, index + 1, input_type, output_type,
                     fields.get("Range", fields.get("Input")), fields["Given"], fields["Compute"]))
    count += 1
assert count == 280
PY
```
