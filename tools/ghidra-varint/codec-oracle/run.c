/* Memory adapter only. Every step, including RET, runs the Sail model. */
#include "oracle.h"
#include <string.h>

void model_init(void);
void model_fini(void);

enum { B = 16, R = 32, SP = 72, SIZE = 80, RETURN_PC = 4096 };
static uint8_t image[784], ram[SIZE];
static uint64_t pc, pending;
static unsigned fetched, missing;
static bool writing;

static _Noreturn void fail(const char *why) {
    fprintf(stderr, "pc=%" PRIu64 " %s\n", pc, why);
    exit(1);
}

uint64_t oracle_read(uint64_t a, const char *kind) {
    if (!strcmp(kind, ":X")) {
        if (a >= sizeof image || a != pc + fetched) fail("fetch");
        ++fetched;
        return image[a];
    }
    if (strcmp(kind, ":R") || writing || a >= SIZE || a == missing) fail("read");
    printf("r %" PRIu64 " %u\n", a, ram[a]);
    return ram[a];
}

void __wrap_platform_read_mem(lbits *d, int k, uint64_t w, sbits a, const mpz_t n) {
    fail("untagged read");
}

static void check_write(uint64_t w, sbits a, const mpz_t n) {
    if (w != 64 || a.len != 64 || a.bits >= SIZE || mpz_cmp_ui(n, 1)) fail("write span");
}

unit __wrap_platform_write_mem_ea(int k, uint64_t w, sbits a, const mpz_t n) {
    check_write(w, a, n);
    if (writing || k != zWrite_plain) fail("unexpected write");
    writing = true;
    pending = a.bits;
    return UNIT;
}

bool __wrap_platform_write_mem(int k, uint64_t w, sbits a, const mpz_t n, lbits d) {
    check_write(w, a, n);
    if (k != zWrite_plain || !writing || pending != a.bits || d.len != 8 ||
        mpz_sgn(*d.bits) < 0 || mpz_cmp_ui(*d.bits, 255) > 0) fail("write data");
    writing = false;
    ram[a.bits] = mpz_get_ui(*d.bits);
    if (a.bits == missing) missing = SIZE;
    printf("w %" PRIu64 " %u\n", a.bits, ram[a.bits]);
    return true;
}

static void healthy(void) {
    if (have_exception)
        fail(current_exception->kind == Kind_zEmsg ? current_exception->variants.zEmsg : "exception");
    if (zms_reg || zfault_reg || writing) fail("stopped");
}

int main(void) {
    for (unsigned i = 0; i < sizeof image; ++i)
        if (scanf("%2hhx", &image[i]) != 1) fail("image");
    unsigned get, x, a, b, fuel;
    if (scanf("%u %u %u %u %u %u", &get, &x, &a, &b, &fuel, &missing) != 6 ||
        get > 1 || x >= 16384 || a > 255 || b > 255 || fuel > 16 || missing > SIZE)
        fail("input");
    memset(ram, 0xa5, SIZE);
    ram[B] = a;
    ram[B+1] = b;
    for (unsigned i = 0; i < 8; ++i) ram[SP+i] = (uint64_t)RETURN_PC >> (8*i);

    model_init();
    zapp_view = true;
    zlog_register_writes = false;
    zms_reg = zfault_reg = false;
    zmsrs.data[0] = zseg_hidden_attrs.data[1] = zctrs.data[0] = zseg_visibles.data[1] = 0;
    zseg_visibles.data[3] = zseg_hidden_attrs.data[3] = 0;
    zinitialise_64_bit_mode(UNIT);
    zrip = get ? 272 : 192;
    zrdi = B;
    zrsi = get ? R : x;
    zrsp = SP;
    zrax = zrdx = zrcx = zrflags.zbits = 0;
    for (unsigned i = 0; i < fuel; ++i) {
        pc = zrip;
        fetched = 0;
        healthy();
        zx86_fetch_decode_execute(UNIT);
        healthy();
        if (!fetched) fail("no fetch");
        printf("p %" PRIu64 " %u %" PRIu64 "\n", pc, fetched, zrip);
        if (image[pc] == 0xc3 && fetched == 1) {
            if (zrip != RETURN_PC || zrsp != SP + 8) fail("pop");
            printf("ok %" PRIu64 "\n", zrax & (get ? UINT64_C(255) : UINT64_C(0xffffffff)));
            for (unsigned j = 0; j < SIZE; ++j) printf("%02x", ram[j]);
            puts("");
            model_fini();
            return 0;
        }
        if (zrsp != SP || zrip == pc) fail("control");
    }
    fail("fuel");
}
