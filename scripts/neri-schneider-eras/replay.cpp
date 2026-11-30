#include "algorithms/benjoffe_article_2.hpp"
#include "algorithms/boost.hpp"
#include "algorithms/neri_schneider.hpp"
#include "algorithms/neri_schneider_eras.hpp"

#include <array>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <limits>
#include <type_traits>

static_assert(std::is_same_v<int32_t, int> && std::is_same_v<uint32_t, unsigned int>);
constexpr int64_t word_size = int64_t{1} << 32;
constexpr int64_t min_day = std::numeric_limits<int32_t>::min();
constexpr int64_t max_day = std::numeric_limits<int32_t>::max();
constexpr int64_t first_exact = -2147468786;
static_assert(neri_schneider_eras::K == -first_exact);
static_assert(neri_schneider_eras::L == 5877600);
static_assert(first_exact - min_day == 14862);

int64_t floor_div(int64_t n, int64_t positive) {
    return n / positive - (n % positive < 0);
}

int64_t january_start(int64_t year) {
    const auto prior = year - 1;
    return 365 * prior + floor_div(prior, 4) - floor_div(prior, 100) + floor_div(prior, 400);
}

int64_t civil_day(date32_t date) {
    const auto [year, month, day] = date;
    const bool leap = year % 4 == 0 && (year % 100 != 0 || year % 400 == 0);
    const std::array<uint32_t, 12> lengths{31, leap ? 29u : 28u, 31, 30, 31, 30,
                                           31, 31, 30, 31, 30, 31};
    assert(1 <= month && month <= lengths.size());
    assert(1 <= day && day <= lengths[month - 1]);
    auto start = january_start(year) - january_start(1970);
    for (uint32_t m = 1; m < month; ++m) {
        start += lengths[m - 1];
    }
    return start + day - 1;
}

int32_t source_encode(date32_t date) {
    return neri_schneider_eras::to_rata_die(date.year, date.month, date.day);
}

void check(int32_t day) {
    const auto eras = neri_schneider_eras::to_date(day);
    const auto article2 = benjoffe_article_2::to_date(day);
    const int64_t offset = day < first_exact ? word_size : 0;
    assert(civil_day(article2) == day);
    assert(civil_day(eras) - civil_day(article2) == offset);
    assert(source_encode(eras) == day);
    if (day >= first_exact) {
        assert(eras == article2);
    }
    if (-12699422 <= day && day <= 1061042401) {
        assert(eras == neri_schneider{}.to_date(day));
    }
    if (-208188 <= day && day <= 2932896) {
        assert(eras == boost::to_date(day));
    }
}

struct Fixture {
    int32_t day;
    date32_t date;
};

int main() {
    const Fixture fixtures[] = {
        {min_day, {5881580, 7, 12}}, {first_exact - 1, {5881621, 3, 20}},
        {first_exact, {-5877600, 3, 1}}, {first_exact + 1, {-5877600, 3, 2}},
        {-12699422, {-32800, 3, 1}}, {-208188, {1400, 1, 1}},
        {-25509, {1900, 2, 28}}, {-25508, {1900, 3, 1}}, {0, {1970, 1, 1}},
        {11016, {2000, 2, 29}}, {2932896, {9999, 12, 31}},
        {1061042401, {2907005, 6, 5}}, {1061042402, {2907005, 6, 6}},
        {max_day, {5881580, 7, 11}},
    };
    for (const auto &[day, date] : fixtures) {
        assert(neri_schneider_eras::to_date(day) == date);
        check(day);
    }
    for (auto day = min_day; day < first_exact; ++day) {
        check(static_cast<int32_t>(day));
    }

    // Sample each aligned Gregorian era boundary and its immediate neighbors.
    for (int64_t era = 0; era < word_size; era += 146097) {
        for (int64_t n : {era - 1, era, era + 1}) {
            if (0 <= n && n < word_size) {
                check(static_cast<int32_t>(n + first_exact));
            }
        }
    }

    const date32_t before{-5877600, 2, 29};
    const date32_t after{5881580, 7, 12};
    assert(civil_day(before) == first_exact - 1 && source_encode(before) == -1105939217);
    assert(civil_day(after) == max_day + 1 && source_encode(after) == min_day);
    std::cout << "Passed pinned endpoints, all 14862 wrapping inputs, and every era seam neighborhood\n";
}
