/* Test adapter for the Sail C backend. The model performs every instruction. */
#include "oracle.h"
#include "read.h"
#include <string.h>

void model_init(void);
void model_fini(void);

static unsigned char image[33], stack[8];
static size_t readable, fetched, loaded;
static uint64_t pc;

static _Noreturn void fail(const char *reason) {
    fprintf(stderr, "pc=%" PRIu64 " %s\n", pc, reason);
    exit(1);
}

uint64_t oracle_read(uint64_t addr, const char *kind) {
    if (!strcmp(kind, ":X")) {
        if (addr >= sizeof image || addr != pc + fetched) fail("invalid fetch");
        fetched++;
        return image[addr];
    }
    if (strcmp(kind, ":R") || addr != 8 + loaded || loaded >= readable)
        fail("invalid data read");
    return stack[loaded++];
}

/* Reject accesses that bypass the checked byte maps, including stores. */
void __wrap_platform_read_mem(lbits *d, int k, uint64_t w, sbits a, const mpz_t n) {
    fail("untagged read");
}
unit __wrap_platform_write_mem_ea(int k, uint64_t w, sbits a, const mpz_t n) {
    fail("write address");
}
bool __wrap_platform_write_mem(int k, uint64_t w, sbits a, const mpz_t n, lbits d) {
    fail("write");
}

static void healthy(void) {
    if (have_exception)
        fail(current_exception->kind == Kind_zEmsg ? current_exception->variants.zEmsg
                                                   : "Sail exception");
    if (zms_reg || zfault_reg) fail("stopped");
}

int main(void) {
    for (size_t i = 0; i < sizeof image; i++)
        if (scanf("%2hhx", &image[i]) != 1) fail("image");
    uint64_t x, target, ax;
    unsigned status, fuel, flags;
    if (scanf("%" SCNu64 " %" SCNu64 " %" SCNu64 " %u %zu %u %u",
              &x, &ax, &target, &flags, &readable, &status, &fuel) != 7 ||
        readable > sizeof stack || fuel > 32) fail("test parameters");
    for (size_t i = 0; i < sizeof stack; i++)
        stack[i] = target >> (8 * i);

    model_init();
    zapp_view = true;
    zlog_register_writes = false;
    zms_reg = status & 1;
    zfault_reg = status & 2;
    zmsrs.data[0] = zseg_hidden_attrs.data[1] = zctrs.data[0] = zseg_visibles.data[1] = 0;
    zinitialise_64_bit_mode(UNIT);
    if (zmsrs.data[0] != 1024 || zseg_hidden_attrs.data[1] != 512) fail("mode");
    zrip = 0;
    zrsp = 8;
    zrax = ax;
    zrdi = x;
    zrflags.zbits = flags;

    for (unsigned i = 0; i < fuel; i++) {
        pc = zrip;
        fetched = loaded = 0;
        healthy();
        zx86_fetch_decode_execute(UNIT);
        healthy();
        if (!fetched) fail("no fetch");
        printf("%" PRIu64 " %zu %zu %" PRIu64 " %" PRIu64 " %" PRIu64
               " %" PRIu64 " %" PRIu64 " %" PRIu64 "\n",
               pc, fetched, loaded, zrip, zrsp, zrdi, zrax, (zrflags.zbits >> 6) & 1,
               (zrflags.zbits >> 11) & 1);
        if (image[pc] == 0xc3 && fetched == 1) {
            if (loaded != 8 || zrip != target || zrsp != 16) fail("bad pop");
            model_fini();
            return 0;
        }
        if (loaded || zrsp != 8 || zrip == pc) fail("unexpected effects");
    }
    fail("fuel");
}
