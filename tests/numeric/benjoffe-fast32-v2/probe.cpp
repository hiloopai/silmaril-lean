#include <bit>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <limits>
#include <type_traits>

#include "eaf/date.hpp"

#ifdef FORCE_CMP64
#define __APPLE__ 1
#define __aarch64__ 1
#endif
#include "algorithms/benjoffe_fast32_v2.hpp"
#ifdef FORCE_CMP64
#undef __APPLE__
#undef __aarch64__
#endif

using Algorithm = benjoffe_fast32_v2;

static_assert(std::is_same_v<int32_t, int> && std::is_same_v<uint32_t, unsigned int>);
static_assert(std::numeric_limits<double>::is_iec559 &&
              std::numeric_limits<double>::digits == 53);
static_assert(std::bit_cast<uint64_t>(36524.25) == 0x40e1d58800000000);
static_assert(std::bit_cast<uint64_t>(365.25) == 0x4076d40000000000);
static_assert(std::bit_cast<uint64_t>(30.6) == 0x403e99999999999a);
static_assert(Algorithm::CEN_MUL == 3853261555u);
static_assert(Algorithm::YRS_MUL == -376287347);
static_assert(Algorithm::CUTOFF == 3598247755u);

struct Fixture {
  int32_t input;
  date32_t expected;
  int32_t delta;
};

#if PROFILE == 1
constexpr char profile = 'A';
static_assert(Algorithm::SCALE == 8 && Algorithm::ERAS == 4331);
static_assert(Algorithm::MSIZE == 256 && Algorithm::YRS_CYCLE == 2);
static_assert(Algorithm::D_SHIFT == 632026638 && Algorithm::Y_SHIFT == 1732400);
static_assert(Algorithm::YPT_MUL == 3056 && Algorithm::DAY_MUL == 513382809);
static_assert(Algorithm::SHIFT_1 == -2307 && Algorithm::SHIFT_0 == 765);
constexpr Fixture boundaries[] = {
    {-104612200, {-284449, 7, 11}, -1}, {-104612199, {-284449, 7, 13}, 0},
    {103173366, {284449, 1, 30}, 0}, {103173367, {284449, 2, 1}, 1},
};
#elif PROFILE == 2
constexpr char profile = 'B';
static_assert(Algorithm::SCALE == 16 && Algorithm::ERAS == 3991);
static_assert(Algorithm::MSIZE == 65536 && Algorithm::YRS_CYCLE == 512);
static_assert(Algorithm::D_SHIFT == 582353658 && Algorithm::Y_SHIFT == 1596400);
static_assert(Algorithm::YPT_MUL == 782256 && Algorithm::DAY_MUL == 2005401);
static_assert(Algorithm::SHIFT_1 == -590680 && Algorithm::SHIFT_0 == 195752);
constexpr Fixture boundaries[] = {
    {-580697040, {-1587925, 7, 3}, -1}, {-580697039, {-1587925, 7, 5}, 0},
    {579192475, {1587745, 2, 19}, 0}, {579192476, {1587745, 2, 21}, 1},
};
#elif PROFILE == 3
constexpr char profile = 'C';
static_assert(Algorithm::SCALE == 12 && Algorithm::ERAS == 4022);
static_assert(Algorithm::MSIZE == 4096 && Algorithm::YRS_CYCLE == 32);
static_assert(Algorithm::D_SHIFT == 586882665 && Algorithm::Y_SHIFT == 1608800);
static_assert(Algorithm::YPT_MUL == 48891 && Algorithm::DAY_MUL == 32086425);
static_assert(Algorithm::SHIFT_1 == -36917 && Algorithm::SHIFT_0 == 12235);
constexpr Fixture boundaries[] = {
    {-559287962, {-1529309, 7, 27}, -1}, {-559287961, {-1529309, 7, 29}, 0},
    {557741032, {1529013, 1, 30}, 0}, {557741033, {1529013, 2, 1}, 1},
};
#else
#error Select PROFILE 1, 2 or 3
#endif

// January-start oracle, independent of the reversed Julian and inverse kernels.
int64_t epochDay(date32_t date) {
  const int64_t prev = int64_t(date.year) - 1;
  const auto floorDiv = [prev](int divisor) {
    return prev / divisor - (prev % divisor < 0);
  };
  const bool leap = date.year % 4 == 0 && (date.year % 100 != 0 || date.year % 400 == 0);
  constexpr uint32_t lengths[] = {31, 28, 31, 30, 31, 30, 31, 31, 30, 31, 30, 31};
  if (date.month < 1 || date.month > 12 || date.day < 1 ||
      date.day > lengths[date.month - 1] + (leap && date.month == 2)) {
    std::cerr << "invalid Gregorian tuple\n";
    std::exit(1);
  }
  int64_t result = 365 * prev + floorDiv(4) - floorDiv(100) + floorDiv(400) - 719162;
  for (uint32_t m = 1; m < date.month; ++m)
    result += lengths[m - 1] + (leap && m == 2);
  return result + date.day - 1;
}

void check(Fixture fixture, bool report) {
  const auto actual = Algorithm::to_date(fixture.input);
  const auto observed = epochDay(actual);
  const auto delta = observed - fixture.input;
  if (!(actual == fixture.expected) || delta != fixture.delta ||
      Algorithm::to_rata_die(actual.year, actual.month, actual.day) != observed) {
    std::cerr << "profile " << profile << " disagrees at day " << fixture.input << '\n';
    std::exit(1);
  }
  if (report) {
#ifdef FORCE_CMP64
    constexpr int width = 64;
#else
    constexpr int width = 32;
#endif
    std::cout << profile << '\t' << width << '\t' << fixture.input << '\t'
              << actual.year << ',' << actual.month << ',' << actual.day << '\t' << delta << '\n';
  }
}

int main() {
  for (const auto fixture : boundaries)
    check(fixture, true);
  for (const auto fixture : {
           Fixture{-719529, {-1, 12, 31}, 0}, Fixture{-719528, {0, 1, 1}, 0},
           Fixture{-719469, {0, 2, 29}, 0}, Fixture{-719468, {0, 3, 1}, 0},
           Fixture{0, {1970, 1, 1}, 0}, Fixture{11016, {2000, 2, 29}, 0},
           Fixture{11017, {2000, 3, 1}, 0},
       })
    check(fixture, false);
  for (const auto date : {date32_t{-5877641, 6, 23}, date32_t{5881580, 7, 11}})
    if (Algorithm::to_rata_die(date.year, date.month, date.day) != epochDay(date))
      return 1;
}
