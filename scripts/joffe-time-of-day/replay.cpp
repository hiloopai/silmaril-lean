// Compile against the files checked by replay.py.
#include "time/algorithms/benjoffe.hpp"
#include "time/algorithms/consroe.hpp"
#include "time/algorithms/neri.hpp"
#include "time/algorithms/traditional.hpp"
#include "originals.hpp"

#include <cassert>
#include <iostream>

static TIME_S elapsed(uint64_t t) {
    return {uint32_t(t / 3600), uint32_t(t / 60 % 60), uint32_t(t % 60)};
}

static TIME_SUBUNIT elapsed_subsecond(uint64_t t, uint64_t scale) {
    const auto whole = elapsed(t / scale);
    return {whole.hour, whole.min, whole.sec, uint32_t(t % scale)};
}

int main() {
    const auto neri_original = [](uint32_t t) { return neri_schneider::to_time(t); };
    using Whole = TIME_S (*)(uint32_t);
    const Whole ordinary[] = {
        time_traditional1, time_traditional2, time_traditional3, time_traditional1_fp,
        time_neri, time_neri_fp, neri_original,
        time_benjoffe_v1, time_benjoffe_v1_fp, time_benjoffe_v2, time_benjoffe_v2_64,
        time_benjoffe_v3, time_benjoffe_v3b, time_benjoffe_v3c, time_benjoffe_v3_64,
        time_benjoffe_v3_64b, time_benjoffe_v4,
        time_consroe_1, time_consroe_2, time_bogo_1, time_bogo_2,
    };
    const Whole leap[] = {time_benjoffe_leap0, time_benjoffe_leap1, time_benjoffe_leap2};
    for (uint32_t t = 0; t < 86400; ++t) {
        for (const auto f : ordinary) assert(f(t) == elapsed(t));
        for (const auto f : leap) assert(f(t) == elapsed(t));
    }
    const TIME_S extra{23, 59, 60};
    for (const auto f : leap) assert(f(86400) == extra);

    const auto check_boundary = [](Whole f, uint32_t end) {
        assert(f(end) == elapsed(end));
        assert(!(f(end + 1) == elapsed(end + 1)));
    };
    for (const Whole f : {time_benjoffe_v2, time_benjoffe_v2_64, time_benjoffe_v3b})
        check_boundary(f, 2255818);
    const Whole hour_limited[] = {
        time_traditional1_fp, neri_original, time_benjoffe_v1_fp, time_benjoffe_v3,
        time_benjoffe_v3c, time_benjoffe_v3_64, time_benjoffe_v3_64b,
    };
    for (const auto f : hour_limited) check_boundary(f, 2257198);
    for (const Whole f : {time_neri, time_neri_fp}) check_boundary(f, 97612918);
    check_boundary(time_benjoffe_v4, 115199);
    check_boundary(time_consroe_1, 1198378);
    check_boundary(time_consroe_2, 41288398);
    check_boundary(time_bogo_1, 1198378);
    check_boundary(time_bogo_2, 6100858);

    for (const uint32_t t : {0u, 999u, 1000u, 59999u, 60000u, 3599999u, 3600000u,
                            86399999u, 2257198999u}) {
        assert(time_benjoffe_ms1(t) == elapsed_subsecond(t, 1000));
        assert(time_benjoffe_ms2(t) == elapsed_subsecond(t, 1000));
    }
    assert(!(time_benjoffe_ms1(2257199000u) == elapsed_subsecond(2257199000u, 1000)));
    assert(time_benjoffe_ms2(UINT32_MAX) == elapsed_subsecond(UINT32_MAX, 1000));

    const auto nanos = {time_benjoffe_ns1, time_benjoffe_ns2, time_benjoffe_ns3,
                       time_benjoffe_ns4, time_benjoffe_ns5, time_benjoffe_ns6};
    for (const uint64_t t : {0ull, 999999999ull, 1000000000ull, 5000000001ull, 59999999999ull,
                            60000000000ull, 3599999999999ull, 3600000000000ull, 86399999999999ull})
        for (const auto f : nanos) assert(f(t) == elapsed_subsecond(t, 1000000000));
    constexpr uint64_t ns1_end = 2255818999999999ull;
    constexpr uint64_t ns2_end = 4294967295999999999ull;
    assert(time_benjoffe_ns1(ns1_end) == elapsed_subsecond(ns1_end, 1000000000));
    assert(time_benjoffe_ns2(ns2_end) == elapsed_subsecond(ns2_end, 1000000000));
    assert(time_benjoffe_ns2(ns2_end + 1) == elapsed_subsecond(ns2_end + 1, 1000000000));
    assert(time_benjoffe_ns2(UINT64_MAX) == elapsed_subsecond(UINT64_MAX, 1000000000));
    constexpr uint64_t ns5_product_wrap = 94559031295488ull;
    constexpr uint64_t ns6_product_wrap = 262144000138240ull;
    assert(!(time_benjoffe_ns5(ns5_product_wrap) == elapsed_subsecond(ns5_product_wrap, 1000000000)));
    assert(!(time_benjoffe_ns6(ns6_product_wrap) == elapsed_subsecond(ns6_product_wrap, 1000000000)));
    std::cout << "Pinned native time-of-day replay passed\n";
}
