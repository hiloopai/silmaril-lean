#include <cassert>
#include <cstdint>
#include <iostream>
#include <limits>
#include <type_traits>

#include "algorithms/_portable_uint128.hpp"
#include "eaf/date.hpp"

// Include all dependencies before setting the source's profile macros.
// Select both branches explicitly, regardless of the compiler's target.
#pragma push_macro("__aarch64__")
#pragma push_macro("_M_ARM64")
#undef __aarch64__
#undef _M_ARM64
#define benjoffe_fast64 fast64_other
#include "algorithms/benjoffe_fast64.hpp"
#undef benjoffe_fast64
#undef EAF_ALGORITHMS_BENJOFFE_FAST64_H
#define __aarch64__ 1
#define benjoffe_fast64 fast64_arm
#include "algorithms/benjoffe_fast64.hpp"
#undef benjoffe_fast64
#pragma pop_macro("_M_ARM64")
#pragma pop_macro("__aarch64__")

static_assert(fast64_other::SCALE == 32 && fast64_arm::SCALE == 1);
static_assert(fast64_other::D_SHIFT == 2147490819u && fast64_other::ERAS == 14704);
static_assert(std::is_same_v<decltype(fast64_other::D_SHIFT - std::int32_t{}), std::uint32_t>);
static_assert(std::is_same_v<decltype(std::int32_t{} + 5880000), std::int32_t>);
static_assert(std::numeric_limits<uint128_t>::digits == 128);

constexpr auto min_day = std::numeric_limits<std::int32_t>::min();
constexpr auto max_day = std::numeric_limits<std::int32_t>::max();
constexpr std::int32_t min_exact = -2147476476;

struct Fixture {
  std::int32_t input;
  date32_t expected;
};

constexpr Fixture fixtures[] = {
    {min_day, {5881580, 7, 12}},
    {min_day + 1, {5881580, 7, 13}},
    {min_exact - 2, {5881600, 2, 28}},
    {min_exact - 1, {5881600, 2, 29}},
    {min_exact, {-5877621, 2, 10}},
    {min_exact + 1, {-5877621, 2, 11}},
    {-719528, {0, 1, 1}},
    {-1, {1969, 12, 31}},
    {0, {1970, 1, 1}},
    {11016, {2000, 2, 29}},
    {max_day - 1, {5881580, 7, 10}},
    {max_day, {5881580, 7, 11}},
};

std::int64_t floor_div(std::int64_t x, std::int64_t y) {
  return x / y - (x % y < 0);
}

// January-based Gregorian oracle, independent of the source's inverse.
std::int64_t epoch_day(date32_t date) {
  std::uint32_t lengths[] = {31, 28, 31, 30, 31, 30, 31, 31, 30, 31, 30, 31};
  const std::int64_t previous = std::int64_t{date.year} - 1;
  const bool leap = date.year % 4 == 0 && (date.year % 100 != 0 || date.year % 400 == 0);
  lengths[1] += leap;
  assert(1 <= date.month && date.month <= 12);
  assert(1 <= date.day && date.day <= lengths[date.month - 1]);
  auto result = 365 * previous + floor_div(previous, 4) - floor_div(previous, 100)
      + floor_div(previous, 400) - 719162 + date.day - 1;
  for (std::uint32_t i = 0; i + 1 < date.month; ++i) {
    result += lengths[i];
  }
  return result;
}

template <class Profile>
void check(const char* name) {
  const auto check_day = [](std::int32_t input) {
    const auto date = Profile::to_date(input);
    const std::int64_t error = input < min_exact ? (std::int64_t{1} << 32) : 0;
    assert(epoch_day(date) == std::int64_t{input} + error);
    assert(Profile::to_rata_die(date.year, date.month, date.day) == input);
  };

  for (const auto& fixture : fixtures) {
    assert(Profile::to_date(fixture.input) == fixture.expected);
    check_day(fixture.input);
  }
  for (std::int64_t input = min_day; input < min_exact; ++input) {
    check_day(static_cast<std::int32_t>(input));
  }

  // Test the exact inverse on the Gregorian dates the source decoder misses.
  assert(Profile::to_rata_die(-5877641, 6, 23) == min_day);
  assert(Profile::to_rata_die(-5877621, 2, 9) == min_exact - 1);
  std::cout << name << ": 12 fixtures and " << std::int64_t{min_exact} - min_day
            << " wrapping inputs passed\n";
}

int main() {
  check<fast64_other>("non-ARM");
  check<fast64_arm>("ARM");
}
