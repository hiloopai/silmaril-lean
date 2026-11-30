#include "algorithms/boost.hpp"
#include "algorithms/boost_benjoffe_1.hpp"
#include "algorithms/boost_benjoffe_2.hpp"

#include <array>
#include <cassert>
#include <cstdint>
#include <cstdio>
#include <limits>
#include <string>
#include <string_view>
#include <type_traits>
#include <utility>

static_assert(std::is_same_v<int32_t, int> && std::is_same_v<uint32_t, unsigned int>);
static_assert(std::numeric_limits<unsigned short>::digits == 16);
static_assert(std::numeric_limits<unsigned long>::digits == 32 ||
              std::numeric_limits<unsigned long>::digits == 64);

namespace {

constexpr int32_t lower = -2472632;
constexpr int32_t upper = 1071247143;
constexpr int32_t inverse_upper = 21463899;
constexpr int32_t cycle = 146097;

int64_t floor_div(int64_t n, int64_t d) {
  return n / d - (n % d < 0);
}

int64_t january_start(int64_t year) {
  const auto y = year - 1;
  return 365 * y + floor_div(y, 4) - floor_div(y, 100) + floor_div(y, 400) - 719162;
}

uint32_t month_length(int year, uint32_t month) {
  constexpr std::array<uint32_t, 12> lengths{31, 28, 31, 30, 31, 30, 31, 31, 30, 31, 30, 31};
  const bool leap = year % 4 == 0 && (year % 100 != 0 || year % 400 == 0);
  return lengths.at(month - 1) + (month == 2 && leap);
}

date32_t reference(int32_t day) {
  int32_t year = static_cast<int32_t>(floor_div(400 * (int64_t{day} + 719528), cycle));
  while (january_start(year) > day)
    --year;
  while (january_start(year + 1) <= day)
    ++year;
  auto ordinal = static_cast<uint32_t>(day - january_start(year));
  uint32_t month = 1;
  while (ordinal >= month_length(year, month))
    ordinal -= month_length(year, month++);
  return {year, month, ordinal + 1};
}

template <typename Algorithm>
int32_t encode(date32_t date) {
  return Algorithm::to_rata_die(date.year, date.month, date.day);
}

void check_day(int32_t day, bool compare_boost = false) {
  const auto expected = reference(day);
  assert(boost_benjoffe_1::to_date(day) == expected);
  assert(boost_benjoffe_2::to_date(day) == expected);
  if (day <= inverse_upper) {
    assert(encode<boost_benjoffe_1>(expected) == day);
    assert(encode<boost_benjoffe_2>(expected) == day);
  }
  if (compare_boost) {
    assert(boost::to_date(day) == expected);
    assert(encode<boost>(expected) == day);
  }
}

void check_boundaries() {
  const date32_t origin{-4800, 3, 1};
  const date32_t low_alias{-4740, 7, 12};
  const date32_t high_invalid{696992, 4293563715u, 858993473u};
  assert(reference(lower) == origin);
  assert((reference(upper) == date32_t{2934945, 1, 22}));
  assert(boost_benjoffe_1::to_date(lower - 1) == low_alias);
  assert(boost_benjoffe_2::to_date(lower - 1) == low_alias);
  assert(boost_benjoffe_1::to_date(upper + 1) == high_invalid);
  assert(boost_benjoffe_2::to_date(upper + 1) == origin);
  assert((boost_benjoffe_1::to_date(2145011015) == date32_t{1398844, 4292160136u, 1717986925u}));
  assert(boost_benjoffe_2::to_date(2145011015) == low_alias);

  assert((reference(inverse_upper) == date32_t{60736, 2, 29}));
  assert((reference(inverse_upper + 1) == date32_t{60736, 3, 1}));
  for (const auto& [date, expected] : {
           std::pair{date32_t{-4800, 2, 29}, inverse_upper},
           std::pair{date32_t{60736, 3, 1}, lower},
           std::pair{date32_t{1900, 2, 29}, -25508},
       }) {
    assert(encode<boost_benjoffe_1>(date) == expected);
    assert(encode<boost_benjoffe_2>(date) == expected);
  }
}

int overflow_probe(std::string_view mode, int32_t input, uint32_t month) {
  if (mode == "decode1")
    return boost_benjoffe_1::to_date(input).year;
  if (mode == "decode2")
    return boost_benjoffe_2::to_date(input).year;
  if (mode == "encode1")
    return boost_benjoffe_1::to_rata_die(input, month, 1);
  assert(mode == "encode2");
  return boost_benjoffe_2::to_rata_die(input, month, 1);
}

} // namespace

int main(int argc, char** argv) {
  if (argc == 4) {
    const auto input = static_cast<int32_t>(std::stoll(argv[2]));
    const auto month = static_cast<uint32_t>(std::stoul(argv[3]));
    std::printf("%d\n", overflow_probe(argv[1], input, month));
    return 0;
  }

  check_boundaries();
  for (int32_t day = -208188; day <= 2932896; ++day)
    check_day(day, true);
  for (int32_t i = 0; i < cycle; ++i) {
    check_day(lower + i);
    check_day(upper - i);
    check_day(inverse_upper - i);
  }
  for (int64_t i = 0; i <= 100000; ++i)
    check_day(static_cast<int32_t>(lower + i * (upper - lower) / 100000));

  std::printf("unsigned long: %d bits\n", std::numeric_limits<unsigned long>::digits);
  std::puts("Passed 3141085 public Boost days, 3 full Gregorian cycles, 100001 spread inputs, and boundary witnesses.");
}
