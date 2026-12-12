/*
 * The AArch64 differential harness (untrusted tooling): run single A64 instructions, or whole
 * fixture functions, on the CPU it runs on (or on qemu-aarch64) and print one line per case or
 * run: the start state and what happened, as the vector file formats of README.md.
 *
 * Built by gen.py, which writes `cases.h` (the cases of cases.txt as a C table and the build
 * header strings) and `runs.h` (the runs of runs.txt, with the fixture words of
 * fixtures/pinned/words.txt) next to this file:
 *
 *   aarch64-linux-gnu-gcc -O2 -static -Wall -Wextra -Werror -o harness driver.c
 *   harness [--runs] --oracle <string> --harness-sha256 <64 hex>
 *
 * How one case runs. A forked child maps a code page at a fixed address, fills it with the
 * stop word `brk #0xd1ff` and puts the word under test at its start, maps the data pages of
 * the case, and sends itself SIGUSR1. The handler replaces the saved registers of the signal
 * frame with the start state (X0-X30, SP, PC, and NZCV in PSTATE bits 31:28, C5.2.11,
 * p. C5-998) and returns, so the CPU continues in that state at the word under test. The next
 * signal ends the case. A stop at a PC other than the start PC means that the instruction
 * retired: the CPU reached a stop word, or the fetch after a branch faulted. A signal at the
 * start PC is a fault of the instruction itself (for a BRK, "The preferred return address is
 * the address of the breakpoint instruction", D2.7.3.2, p. D2-7295). A branch back to the
 * start PC runs the instruction again. The handler writes the line with write(2) and its own
 * formatting; nothing in a signal handler uses stdio.
 *
 * A run (`--runs`) is set up the same way, with the words of a fixture function at the start
 * of the code page and X30 (the return address) at a stop word after them. The run has
 * returned when it stops with SIGTRAP at the start X30; a signal at the address of one of the
 * fixture's words is a fault of that instruction (for synchronous exceptions other than
 * exception generating instructions, the preferred exception return address is that of the
 * instruction that generates the exception: R_QYCWH, D1.4.1.5, p. D1-7216).
 */
#define _GNU_SOURCE
#include <errno.h>
#include <signal.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/mman.h>
#include <sys/utsname.h>
#include <sys/wait.h>
#include <ucontext.h>
#include <unistd.h>

#define CODE_BASE 0x70000000ULL
#define PAGE_BYTES 0x10000ULL
#define NPAGES 4
#define DATA_BASE(i) (0x70010000ULL + (uint64_t)(i) * PAGE_BYTES)
#define WIN_LO 0x6ff00000ULL
#define WIN_HI 0x70100000ULL
#define ALT_BASE 0x71000000ULL
#define STOP_WORD 0xd43a3fe0u /* brk #0xd1ff */
#define DEFAULT_SP 0x70080000ULL
#define DEFAULT_X(n) (0x003c3c3c00000000ULL + (uint64_t)(n))

/* Page permissions as PROT_* bits: --- , r-- , rw- (data), r-x (code). */
enum { P_NONE = 0, P_R = PROT_READ, P_RW = PROT_READ | PROT_WRITE,
       P_RX = PROT_READ | PROT_EXEC };

struct page_in {
  int mapped;
  int perm;
  unsigned off;    /* the offset of the first listed byte in the page (0 for a case) */
  const char *hex; /* the listed bytes, at `off`; the rest of the page is zero */
};

struct tcase {
  const char *id;
  const char *fixture;   /* a run: the fixture's name; a case: 0 */
  const uint32_t *words; /* the words at the start of the code page; a case has one */
  unsigned nwords;
  uint64_t pc, sp;
  unsigned nzcv;
  uint64_t x[31];
  int code;
  struct page_in page[NPAGES];
};

#include "cases.h"
#include "runs.h"

/* ---- Output without stdio (also used in the signal handlers) ---------------------------- */

static int out_fd = 1;
static char obuf[8192];
static size_t olen;

static void flush_out(void) {
  size_t done = 0;
  while (done < olen) {
    ssize_t n = write(out_fd, obuf + done, olen - done);
    if (n < 0 && errno == EINTR) continue;
    if (n <= 0) _exit(3);
    done += (size_t)n;
  }
  olen = 0;
}

static void put(const char *s) {
  while (*s) {
    if (olen == sizeof obuf) flush_out();
    obuf[olen++] = *s++;
  }
}

static void puthex(uint64_t v, int digits) {
  char t[17];
  for (int i = digits - 1; i >= 0; i--) {
    t[i] = "0123456789abcdef"[v & 0xf];
    v >>= 4;
  }
  t[digits] = 0;
  put(t);
}

static void putdec(long v) {
  char t[24];
  int i = 23;
  int neg = v < 0;
  unsigned long u = neg ? 0UL - (unsigned long)v : (unsigned long)v;
  t[i] = 0;
  do {
    t[--i] = (char)('0' + u % 10);
    u /= 10;
  } while (u);
  if (neg) t[--i] = '-';
  put(t + i);
}

static const char *perm_str(int p) {
  switch (p) {
  case P_RX: return "r-x";
  case P_RW: return "rw-";
  case P_R: return "r--";
  default: return "---";
  }
}

static const char *sig_name(int sig) {
  switch (sig) {
  case SIGTRAP: return "SIGTRAP";
  case SIGSEGV: return "SIGSEGV";
  case SIGBUS: return "SIGBUS";
  case SIGILL: return "SIGILL";
  case SIGALRM: return "SIGALRM";
  default: return "SIG?";
  }
}

static void put_code(int sig, int code) {
  const char *s = 0;
  if (sig == SIGSEGV && code == SEGV_MAPERR) s = "SEGV_MAPERR";
  if (sig == SIGSEGV && code == SEGV_ACCERR) s = "SEGV_ACCERR";
  if (sig == SIGBUS && code == BUS_ADRALN) s = "BUS_ADRALN";
  if (sig == SIGBUS && code == BUS_ADRERR) s = "BUS_ADRERR";
  if (sig == SIGTRAP && code == TRAP_BRKPT) s = "TRAP_BRKPT";
  if (sig == SIGILL && code == ILL_ILLOPC) s = "ILL_ILLOPC";
  if (sig == SIGILL && code == ILL_ILLOPN) s = "ILL_ILLOPN";
  if (sig == SIGILL && code == ILL_ILLTRP) s = "ILL_ILLTRP";
  if (s) put(s);
  else putdec(code);
}

static int hexval(char c) {
  return c >= 'a' ? c - 'a' + 10 : c - '0';
}

/* The number of listed bytes of a data page (strlen is not used in the signal handler). */
static size_t listed(const struct page_in *p) {
  size_t n = 0;
  while (p->hex[n]) n++;
  return n / 2;
}

/* The initial value of byte `off` of a data page with `n` listed bytes: the listed bytes from
   offset p->off, zeros elsewhere. */
static unsigned init_byte(const struct page_in *p, size_t n, size_t off) {
  if (off < p->off || off - p->off >= n) return 0;
  off -= p->off;
  return (unsigned)(hexval(p->hex[2 * off]) * 16 + hexval(p->hex[2 * off + 1]));
}

/* ---- The line -------------------------------------------------------------------------- */

static const struct tcase *cur;

static void put_in(const struct tcase *c) {
  put(c->id);
  if (c->fixture) {
    put(" in fixture=");
    put(c->fixture);
    put(" words=");
    for (unsigned i = 0; i < c->nwords; i++) {
      if (i) put(",");
      puthex(c->words[i], 8);
    }
  } else {
    put(" in word=");
    puthex(c->words[0], 8);
  }
  put(" pc=");
  puthex(c->pc, 16);
  put(" sp=");
  puthex(c->sp, 16);
  put(" nzcv=");
  puthex(c->nzcv, 1);
  for (int i = 0; i < 31; i++) {
    put(" x");
    putdec(i);
    put("=");
    puthex(c->x[i], 16);
  }
  put(" code=");
  put(perm_str(c->code));
  put(" pages=");
  int any = 0;
  for (int i = 0; i < NPAGES; i++) {
    if (!c->page[i].mapped) continue;
    put(any ? ",d" : "d");
    putdec(i);
    put(":");
    put(perm_str(c->page[i].perm));
    if (c->page[i].off) {
      put("@");
      puthex(c->page[i].off, 4);
    }
    put(":");
    put(c->page[i].hex);
    any = 1;
  }
  if (!any) put("-");
}

static void put_state(const mcontext_t *m) {
  put(" pc=");
  puthex(m->pc, 16);
  put(" sp=");
  puthex(m->sp, 16);
  put(" nzcv=");
  puthex((m->pstate >> 28) & 0xf, 1);
  for (int i = 0; i < 31; i++) {
    put(" x");
    putdec(i);
    put("=");
    puthex(m->regs[i], 16);
  }
}

/* Every byte of every mapped data page that differs from its initial value, in address
   order. The pages were made readable before. */
static void put_mem(const struct tcase *c) {
  int any = 0;
  put(" mem=");
  for (int i = 0; i < NPAGES; i++) {
    if (!c->page[i].mapped) continue;
    const volatile unsigned char *p = (const volatile unsigned char *)(uintptr_t)DATA_BASE(i);
    size_t n = listed(&c->page[i]);
    for (size_t off = 0; off < PAGE_BYTES; off++) {
      unsigned b = p[off];
      if (b == init_byte(&c->page[i], n, off)) continue;
      put(any ? "," : "");
      puthex(DATA_BASE(i) + off, 16);
      put(":");
      puthex(b, 2);
      any = 1;
    }
  }
  if (!any) put("-");
}

/* The ESR record of the signal frame, when the kernel gives one (qemu-user does not). */
static int find_esr(const ucontext_t *uc, uint64_t *esr) {
  const unsigned char *base = uc->uc_mcontext.__reserved;
  size_t lim = sizeof uc->uc_mcontext.__reserved, off = 0;
  while (off + sizeof(struct _aarch64_ctx) <= lim) {
    const struct _aarch64_ctx *h = (const struct _aarch64_ctx *)(base + off);
    if (h->magic == 0 || h->size == 0) break;
    if (h->magic == ESR_MAGIC && off + sizeof(struct esr_context) <= lim) {
      *esr = ((const struct esr_context *)h)->esr;
      return 1;
    }
    off += h->size;
  }
  return 0;
}

/* ---- Signal handlers (child) ----------------------------------------------------------- */

/* SIGUSR1: put the start state into the frame; returning starts the instruction. */
static void on_launch(int sig, siginfo_t *si, void *ctx) {
  (void)sig;
  (void)si;
  ucontext_t *uc = ctx;
  mcontext_t *m = &uc->uc_mcontext;
  for (int i = 0; i < 31; i++) m->regs[i] = cur->x[i];
  m->sp = cur->sp;
  m->pc = cur->pc;
  m->pstate = (m->pstate & ~0xf0000000ULL) | ((uint64_t)cur->nzcv << 28);
  sigemptyset(&uc->uc_sigmask); /* no stop signal is blocked while the case runs */
}

/* The `fault` result: the signal came at the PC of the instruction that trapped or faulted. */
static void put_fault(int sig, const siginfo_t *si, const ucontext_t *uc, int fetch_ok) {
  uint64_t esr = 0;
  put("fault ");
  put(sig_name(sig));
  put(" code=");
  put_code(sig, si->si_code);
  put(" addr=");
  puthex((uint64_t)(uintptr_t)si->si_addr, 16);
  put(" esr=");
  if (find_esr(uc, &esr)) puthex(esr, 16);
  else put("none");
  put(fetch_ok ? " fetch=ok" : " fetch=bad");
  put_state(&uc->uc_mcontext);
  put_mem(cur);
}

static void put_unexpected(int sig, uint64_t pc) {
  put("error unexpected-stop ");
  put(sig_name(sig));
  put(" pc=");
  puthex(pc, 16);
}

/* The first SIGTRAP, SIGSEGV, SIGBUS, SIGILL or SIGALRM after the launch ends the case. */
static void on_stop(int sig, siginfo_t *si, void *ctx) {
  ucontext_t *uc = ctx;
  const mcontext_t *m = &uc->uc_mcontext;
  uint64_t pc = m->pc, addr = (uint64_t)(uintptr_t)si->si_addr;
  int readable = 1;
  for (int i = 0; i < NPAGES; i++)
    if (cur->page[i].mapped &&
        mprotect((void *)(uintptr_t)DATA_BASE(i), PAGE_BYTES, PROT_READ) != 0)
      readable = 0;

  put_in(cur);
  put(" out ");
  int in_code = pc >= CODE_BASE && pc < CODE_BASE + PAGE_BYTES;
  int in_window = pc >= WIN_LO && pc < WIN_HI;
  int fetch_ok = (pc & 3) == 0 && in_code && cur->code == P_RX;
  /* A 4-aligned PC that holds one of the words of the case or run (the layout of the page). */
  int at_word = (pc & 3) == 0 && pc >= CODE_BASE && pc - CODE_BASE < 4ULL * cur->nwords;
  uint32_t word_at_pc = pc == CODE_BASE ? cur->words[0] : STOP_WORD; /* for a case */
  if (!readable) {
    put("error mprotect-read");
  } else if (sig == SIGALRM) {
    put("timeout pc=");
    puthex(pc, 16);
  } else if (cur->fixture) {
    /* A run: a fault at a fixture word, or the return to the stop word at the start X30. */
    if (at_word) {
      put_fault(sig, si, uc, fetch_ok);
    } else if (sig == SIGTRAP && pc == cur->x[30] && (pc & 3) == 0 && in_code) {
      put("returned stop=");
      put(sig_name(sig));
      put_state(m);
      put_mem(cur);
    } else {
      put_unexpected(sig, pc);
    }
  } else if (pc == cur->pc) {
    put_fault(sig, si, uc, fetch_ok);
  } else if ((sig == SIGTRAP && (pc & 3) == 0 && in_code && word_at_pc == STOP_WORD) ||
             ((sig == SIGSEGV || sig == SIGBUS) && addr == pc && ((pc & 3) != 0 || in_window))) {
    put("retired stop=");
    put(sig_name(sig));
    put_state(m);
    put_mem(cur);
  } else {
    put_unexpected(sig, pc);
  }
  put("\n");
  flush_out();
  _exit(0);
}

/* ---- One case in a child --------------------------------------------------------------- */

static void child_error(const struct tcase *c, const char *what) {
  put(c->id);
  put(" error ");
  put(what);
  put(" errno=");
  putdec(errno);
  put("\n");
  flush_out();
  _exit(0);
}

/* Map 64 KiB read-write at `addr`, which must be free; 0 on success. */
static int map_at(uint64_t addr, int prot) {
  void *want = (void *)(uintptr_t)addr;
  void *p = mmap(want, PAGE_BYTES, prot, MAP_PRIVATE | MAP_ANONYMOUS | MAP_FIXED_NOREPLACE, -1, 0);
  if (p == MAP_FAILED) return -1;
  if (p != want) { /* kernels before 4.17 treat MAP_FIXED_NOREPLACE as a hint */
    munmap(p, PAGE_BYTES);
    errno = EEXIST;
    return -1;
  }
  return 0;
}

static void child_run(const struct tcase *c) {
  static const char *const map_err[NPAGES] = {"mmap-d0", "mmap-d1", "mmap-d2", "mmap-d3"};
  static const char *const prot_err[NPAGES] = {"mprotect-d0", "mprotect-d1", "mprotect-d2",
                                               "mprotect-d3"};
  cur = c;

  /* 0. The window holds nothing of this process. */
  void *w = mmap((void *)(uintptr_t)WIN_LO, WIN_HI - WIN_LO, PROT_NONE,
                 MAP_PRIVATE | MAP_ANONYMOUS | MAP_FIXED_NOREPLACE, -1, 0);
  if (w == MAP_FAILED) child_error(c, "window-not-free");
  if (w != (void *)(uintptr_t)WIN_LO) {
    munmap(w, WIN_HI - WIN_LO);
    errno = EEXIST;
    child_error(c, "window-not-free");
  }
  munmap(w, WIN_HI - WIN_LO);

  /* 1. The code page: stop words, the words of the case or run from offset 0. */
  if (map_at(CODE_BASE, PROT_READ | PROT_WRITE)) child_error(c, "mmap-code");
  uint32_t *code = (uint32_t *)(uintptr_t)CODE_BASE;
  for (size_t i = 0; i < PAGE_BYTES / 4; i++) code[i] = STOP_WORD;
  for (unsigned i = 0; i < c->nwords; i++) code[i] = c->words[i];
  __builtin___clear_cache((char *)code, (char *)code + PAGE_BYTES);
  if (mprotect(code, PAGE_BYTES, c->code)) child_error(c, "mprotect-code");

  /* 2. The data pages: the listed bytes at their offset, zeros elsewhere. */
  for (int i = 0; i < NPAGES; i++) {
    if (!c->page[i].mapped) continue;
    if (map_at(DATA_BASE(i), PROT_READ | PROT_WRITE)) child_error(c, map_err[i]);
    unsigned char *p = (unsigned char *)(uintptr_t)DATA_BASE(i);
    size_t n = listed(&c->page[i]);
    for (size_t k = 0; k < n; k++)
      p[c->page[i].off + k] = (unsigned char)init_byte(&c->page[i], n, c->page[i].off + k);
    if (mprotect(p, PAGE_BYTES, c->page[i].perm)) child_error(c, prot_err[i]);
  }

  /* 3. The signal stack and the handlers. */
  if (map_at(ALT_BASE, PROT_READ | PROT_WRITE)) child_error(c, "mmap-sigstack");
  stack_t ss = {.ss_sp = (void *)(uintptr_t)ALT_BASE, .ss_size = PAGE_BYTES, .ss_flags = 0};
  if (sigaltstack(&ss, 0)) child_error(c, "sigaltstack");
  struct sigaction sa;
  memset(&sa, 0, sizeof sa);
  sa.sa_flags = SA_SIGINFO | SA_ONSTACK;
  sigfillset(&sa.sa_mask);
  sa.sa_sigaction = on_launch;
  if (sigaction(SIGUSR1, &sa, 0)) child_error(c, "sigaction");
  static const int stops[] = {SIGTRAP, SIGSEGV, SIGBUS, SIGILL, SIGALRM};
  sa.sa_sigaction = on_stop;
  for (size_t i = 0; i < sizeof stops / sizeof stops[0]; i++)
    if (sigaction(stops[i], &sa, 0)) child_error(c, "sigaction");
  sigset_t none;
  sigemptyset(&none);
  sigprocmask(SIG_SETMASK, &none, 0);
  alarm(2);

  /* 4. Launch. The handlers end the child; coming back here is an error. */
  raise(SIGUSR1);
  errno = 0;
  child_error(c, "launch-returned");
}

/* ---- Parent ---------------------------------------------------------------------------- */

/* Run one case in a fresh child; return its line (malloc'd, with the newline). */
static char *run_case(const struct tcase *c) {
  int fds[2];
  char *buf = 0;
  size_t len = 0, cap = 0;
  int st = 0;
  if (pipe(fds)) {
    perror("pipe");
    exit(1);
  }
  fflush(stdout);
  pid_t pid = fork();
  if (pid < 0) {
    perror("fork");
    exit(1);
  }
  if (pid == 0) {
    close(fds[0]);
    out_fd = fds[1];
    olen = 0;
    child_run(c);
    _exit(4);
  }
  close(fds[1]);
  for (;;) {
    if (len + 4096 > cap) {
      cap = cap ? cap * 2 : 65536;
      buf = realloc(buf, cap);
      if (!buf) {
        perror("realloc");
        exit(1);
      }
    }
    ssize_t n = read(fds[0], buf + len, cap - len - 1);
    if (n < 0 && errno == EINTR) continue;
    if (n <= 0) break;
    len += (size_t)n;
  }
  close(fds[0]);
  while (waitpid(pid, &st, 0) < 0 && errno == EINTR) {
  }
  buf[len] = 0;
  int one_line = len > 0 && buf[len - 1] == '\n' && memchr(buf, '\n', len - 1) == 0;
  if (WIFEXITED(st) && WEXITSTATUS(st) == 0 && one_line) return buf;
  free(buf);
  char tmp[256];
  /* Without the core-dump bit, so that the line does not depend on `ulimit -c`. */
  snprintf(tmp, sizeof tmp, "%s crash status=%08x\n", c->id, (unsigned)st & ~0x80u);
  return strdup(tmp);
}

/* The value of ` key=` in the out part of a line, as a number; -1 in *ok when absent. */
static uint64_t out_field(const char *line, const char *key, int *ok) {
  const char *out = strstr(line, " out ");
  char pat[16];
  snprintf(pat, sizeof pat, " %s=", key);
  const char *p = out ? strstr(out, pat) : 0;
  if (!p) {
    *ok = 0;
    return 0;
  }
  return strtoull(p + strlen(pat), 0, 16);
}

static int out_kind(const char *line, const char *kind) {
  const char *out = strstr(line, " out ");
  return out && strncmp(out + 5, kind, strlen(kind)) == 0;
}

static struct tcase default_case(const char *id, const uint32_t *word) {
  struct tcase t;
  memset(&t, 0, sizeof t);
  t.id = id;
  t.words = word;
  t.nwords = 1;
  t.pc = CODE_BASE;
  t.sp = DEFAULT_SP;
  t.code = P_RX;
  for (int i = 0; i < 31; i++) t.x[i] = DEFAULT_X(i);
  for (int i = 0; i < NPAGES; i++) t.page[i].hex = "";
  return t;
}

/* The start-up self-checks; 0 if they pass, else a message in `what`. */
static int self_check(char *what, size_t n) {
  /* (1) NZCV written through the frame is what `mrs x0, nzcv` reads (C5.2.11, p. C5-999). */
  for (unsigned v = 0; v < 16; v++) {
    static const uint32_t mrs = 0xd53b4200u; /* mrs x0, nzcv */
    struct tcase t = default_case("self-check-nzcv", &mrs);
    t.nzcv = v;
    char *line = run_case(&t);
    int ok = 1;
    uint64_t x0 = out_field(line, "x0", &ok), nz = out_field(line, "nzcv", &ok);
    int pass = out_kind(line, "retired ") && ok && x0 == (uint64_t)v << 28 && nz == v;
    free(line);
    if (!pass) {
      snprintf(what, n, "mrs nzcv with nzcv=%x", v);
      return 1;
    }
  }
  /* (2) NOP with every default: only the PC changes, by 4. */
  {
    static const uint32_t nop = 0xd503201fu;
    struct tcase t = default_case("self-check-nop", &nop);
    char *line = run_case(&t);
    int ok = 1, pass = out_kind(line, "retired ");
    pass = pass && out_field(line, "pc", &ok) == CODE_BASE + 4;
    pass = pass && out_field(line, "sp", &ok) == DEFAULT_SP;
    pass = pass && out_field(line, "nzcv", &ok) == 0;
    for (int i = 0; i < 31 && pass; i++) {
      char key[8];
      snprintf(key, sizeof key, "x%d", i);
      pass = out_field(line, key, &ok) == DEFAULT_X(i);
    }
    free(line);
    if (!pass || !ok) {
      snprintf(what, n, "nop");
      return 1;
    }
  }
  /* (3) A store to a read-only page faults with SEGV_ACCERR at the address of the store. */
  {
    static const uint32_t str = 0xf9000001u; /* str x1, [x0] */
    struct tcase t = default_case("self-check-store", &str);
    t.x[0] = DATA_BASE(0);
    t.page[0].mapped = 1;
    t.page[0].perm = P_R;
    char *line = run_case(&t);
    int ok = 1;
    const char *out = strstr(line, " out ");
    const char *code = out ? strstr(out, " code=") : 0;
    int pass = out_kind(line, "fault SIGSEGV ") && code &&
               strncmp(code, " code=SEGV_ACCERR ", 18) == 0 &&
               out_field(line, "addr", &ok) == DATA_BASE(0) && ok;
    free(line);
    if (!pass) {
      snprintf(what, n, "read-only store");
      return 1;
    }
  }
  return 0;
}

static void usage(void) {
  fprintf(stderr, "usage: harness [--runs] --oracle <string> --harness-sha256 <64 hex>\n");
  exit(2);
}

int main(int argc, char **argv) {
  const char *oracle = 0, *hsha = 0;
  int runs = 0;
  for (int i = 1; i < argc;) {
    if (strcmp(argv[i], "--runs") == 0 && !runs) {
      runs = 1;
      i++;
      continue;
    }
    if (i + 1 >= argc) usage();
    if (strcmp(argv[i], "--oracle") == 0 && !oracle) oracle = argv[i + 1];
    else if (strcmp(argv[i], "--harness-sha256") == 0 && !hsha) hsha = argv[i + 1];
    else usage();
    i += 2;
  }
  if (!oracle || !hsha || !*oracle || strlen(hsha) != 64 ||
      strspn(hsha, "0123456789abcdef") != 64)
    usage();

  struct utsname u;
  if (uname(&u)) memset(&u, 0, sizeof u);
  char cpu[128] = "unknown";
  FILE *f = fopen("/sys/devices/system/cpu/cpu0/regs/identification/midr_el1", "r");
  if (f) {
    char t[128];
    if (fgets(t, sizeof t, f)) {
      t[strcspn(t, " \t\r\n")] = 0;
      if (*t) snprintf(cpu, sizeof cpu, "%s", t);
    }
    fclose(f);
  }

  if (runs) {
    printf("# AArch64 fixture run vectors. Generated by tools/aarch64-difftest; do not edit.\n");
    printf("# format: runs-1\n");
  } else {
    printf("# AArch64 differential vectors. Generated by tools/aarch64-difftest; do not edit.\n");
    printf("# format: 1\n");
  }
  printf("# compiler: %s\n", H_COMPILER);
  printf("# assembler: %s\n", H_ASSEMBLER);
  printf("# libc: %s\n", H_LIBC);
  printf("# build: %s\n", H_BUILD);
  if (runs) {
    printf("# sha256 runs.txt: %s\n", H_SHA_RUNS);
    printf("# sha256 fixtures/pinned/words.txt: %s\n", H_SHA_WORDS);
  } else {
    printf("# sha256 cases.txt: %s\n", H_SHA_CASES);
  }
  printf("# sha256 driver.c: %s\n", H_SHA_DRIVER);
  printf("# sha256 gen.py: %s\n", H_SHA_GEN);
  printf("# sha256 harness: %s\n", hsha);
  printf("# oracle: %s\n", oracle);
  printf("# kernel: %s %s %s %s\n", u.sysname, u.release, u.version, u.machine);
  printf("# cpu: %s\n", cpu);
  printf("# page-size: %ld\n", sysconf(_SC_PAGESIZE));
  printf("# layout: code %016llx size %llx fill %08x %s 0", CODE_BASE, PAGE_BYTES, STOP_WORD,
         runs ? "words-at" : "word-at");
  for (int i = 0; i < NPAGES; i++)
    printf("; d%d %016llx size %llx", i, (unsigned long long)DATA_BASE(i), PAGE_BYTES);
  printf("; page bytes after the listed ones 00; window %016llx-%016llx otherwise unmapped\n",
         WIN_LO, WIN_HI);

  char what[128];
  if (self_check(what, sizeof what)) {
    printf("# self-check: FAILED %s\n", what);
    fflush(stdout);
    return 1;
  }
  printf("# self-check: ok (16 nzcv, nop, read-only store)\n");
  const struct tcase *table = runs ? RUNS : CASES;
  int n = runs ? N_RUNS : N_CASES;
  printf("# %s: %d\n", runs ? "runs" : "cases", n);
  for (int i = 0; i < n; i++) {
    char *line = run_case(&table[i]);
    fputs(line, stdout);
    free(line);
  }
  fflush(stdout);
  return 0;
}
