// Replays the typed article pseudocode and the pinned fastdiv entry points.
// See docs/projects/fast-gregorian/joffe-floor-division.md for the source pin.
#include <array>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <limits>

#include "algorithms/benjoffe.hpp"
#include "algorithms/granlund_montgomery_v2.hpp"
#include "algorithms/robison.hpp"

using i64 = std::int64_t;
using u64 = std::uint64_t;
using i128 = __int128;
using u128 = unsigned __int128;

constexpr i64 divisor = 86400;
constexpr i64 truncatedMultiplier = (i128(1) << 77) / divisor + 1;
constexpr i64 selectedMultiplier = (i128(1) << 79) / divisor + 1;
constexpr i64 robisonMultiplier = -4454547087429121353;
constexpr i64 bias = i64(0x6117) << 48;

int main() {
    constexpr auto joffe = fastdiv::BenJoffe::params(divisor);
    constexpr auto gm = fastdiv::GranlundMontgomeryV2::params(divisor);
    constexpr auto robison1 = fastdiv::RobisonV1::params(divisor);
    constexpr auto robison2 = fastdiv::RobisonV2::params(divisor);
    static_assert(truncatedMultiplier == 1749024623285053783 &&
                  selectedMultiplier == 6996098493140215132);
    static_assert(joffe.mode == fastdiv::BenJoffe::ModeSignSelected &&
                  joffe.mul == selectedMultiplier && joffe.shift == 79 &&
                  joffe.upShift == 77 && joffe.downShift == 79);
    static_assert(!gm.isFallback && gm.mul == truncatedMultiplier && gm.shift == 77);
    static_assert(robison1.k == 1 && robison1.An == robisonMultiplier &&
                  robison1.B == bias && robison1.shift == 80);
    static_assert(robison2.k == 1 && robison2.An == robisonMultiplier &&
                  robison2.B == bias && robison2.shift == 80);

    constexpr i64 min = std::numeric_limits<i64>::min();
    constexpr i64 max = std::numeric_limits<i64>::max();
    constexpr i64 lastMultiple = max / divisor * divisor;
    constexpr std::array inputs{
        min, min + 1, -lastMultiple - 1, -lastMultiple, -lastMultiple + 1,
        -2 * divisor - 1, -2 * divisor, -2 * divisor + 1,
        -divisor - 1, -divisor, -divisor + 1, i64(-1), i64(0), i64(1),
        divisor - 1, divisor, divisor + 1,
        lastMultiple - 1, lastMultiple, lastMultiple + 1, max - 1, max
    };
    unsigned carries = 0;
    unsigned narrowOverflows = 0;
    for (i64 x : inputs) {
        const i64 trunc = x / divisor;
        const i64 rem = x % divisor;
        const i64 r = (rem + divisor) % divisor;
        const i64 q = (i128(x) - r) / divisor;
        assert(0 <= r && r < divisor && i128(q) * divisor + r == x);
        assert(i64((i128(x) * truncatedMultiplier) >> 77) + i64(u64(x) >> 63) == trunc);

        const i64 sign = x >> 63;
        const u64 reflected = u64(x ^ sign);
        const i64 xorQuotient = i64(u128(reflected) * gm.mul >> gm.shift) ^ sign;
        const i128 w = i128(x) * robisonMultiplier;
        const i64 highWithBias = (w + bias) >> 64;
        const u64 lo = u64(w);
        const bool carry = lo + u64(bias) < lo;
        carries += carry;
        const i64 highWithAddBack = i64(w >> 64) + x;
        const std::array quotients{
            trunc - (rem < 0),
            trunc - (trunc * divisor > x),
            trunc - (rem != 0 && (x ^ divisor) < 0),
            (x + (x < 0)) / divisor - (x < 0),
            xorQuotient,
            (highWithBias + x) >> 16,
            (highWithAddBack + carry) >> 16,
            i64((i128(x) * (selectedMultiplier + sign)) >> 79),
            fastdiv::GranlundMontgomeryV1::floordiv_ct<divisor>(x),
            fastdiv::GranlundMontgomeryV2::floordiv_ct<divisor>(x),
            fastdiv::RobisonV1::floordiv_ct<divisor>(x),
            fastdiv::RobisonV2::floordiv_ct<divisor>(x),
            fastdiv::BenJoffe::floordiv_ct<divisor>(x)
        };
        for (i64 observed : quotients) {
            assert(observed == q);
            assert(i128(x) - i128(observed) * divisor == r);
        }
        const i128 product = i128(q) * divisor;
        const bool fits = min <= product && product <= max;
        assert(fits == (x >= -lastMultiple));
        if (fits) {
            assert(x - q * divisor == r);
        } else {
            ++narrowOverflows;
        }
        std::cout << x << '\t' << q << '\t' << r << '\n';
    }
    assert(carries > 0 && carries < inputs.size());
    std::cerr << inputs.size() << " fixtures, " << carries << " low-word carries, "
              << narrowOverflows << " out-of-range narrow products\n";
}
