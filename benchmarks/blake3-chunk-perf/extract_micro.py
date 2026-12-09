#!/usr/bin/env python3
"""Controlled kernel micro-benchmark: extracting the sixteen 512-bit blocks of an 8192-bit number.

Each case runs `n` iterations; iteration `j` xors together the sixteen blocks of `v ^^^ j`
(a fresh number each time, so nothing is shared through the kernel's cache). Variants differ only
in how a block is extracted:

* `none`: the number itself sixteen times (the loop and xor cost, subtracted below);
* `shift`: `Nat.shiftRight w (512 t)`;
* `shift_mask`: `Nat.land (Nat.shiftRight w (512 t)) mask` (`PackedNat.slice`);
* `shift_mod`: `Nat.shiftRight w (512 t) % 2 ^ 512`;
* `div_pow`: `w / 2 ^ (512 t)`; `div_pow_mod`: `w / 2 ^ (512 t) % 2 ^ 512`;
* `div_lit`, `div_lit_mod`: `Nat.div` / `Nat.mod` by the same powers written as numerals.

    python3 -I benchmarks/blake3-chunk-perf/extract_micro.py [--runs 5] [--iters 200]
"""
import argparse, os, subprocess, sys, tempfile
sys.set_int_max_str_digits(0)
HERE = os.path.dirname(os.path.abspath(__file__))
REPO = os.path.dirname(os.path.dirname(HERE))
HARNESS = os.path.join(REPO, "benchmarks", "blake3-kernel", "Harness.lean")
M = 2 ** 512 - 1

FORMS = {
    "none": lambda t: "w",
    "shift": lambda t: f"Nat.shiftRight w {512 * t}",
    "shift_mask": lambda t: f"Nat.land (Nat.shiftRight w {512 * t}) {M}",
    "shift_mod": lambda t: f"Nat.shiftRight w {512 * t} % 2 ^ 512",
    "div_pow": lambda t: f"w / 2 ^ {512 * t}",
    "div_pow_mod": lambda t: f"w / 2 ^ {512 * t} % 2 ^ 512",
    "div_lit": lambda t: f"Nat.div w {2 ** (512 * t)}",
    "div_lit_mod": lambda t: f"Nat.mod (Nat.div w {2 ** (512 * t)}) {2 ** 512}",
}
PY = {
    "none": lambda w, t: w,
    "shift": lambda w, t: w >> (512 * t),
    "shift_mask": lambda w, t: (w >> (512 * t)) & M,
    "shift_mod": lambda w, t: (w >> (512 * t)) % 2 ** 512,
    "div_pow": lambda w, t: w >> (512 * t),
    "div_pow_mod": lambda w, t: (w >> (512 * t)) % 2 ** 512,
    "div_lit": lambda w, t: w >> (512 * t),
    "div_lit_mod": lambda w, t: (w >> (512 * t)) % 2 ** 512,
}


def main():
    p = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    p.add_argument("--runs", type=int, default=5)
    p.add_argument("--iters", type=int, default=200)
    p.add_argument("--reps", type=int, default=2)
    a = p.parse_args()
    v = int.from_bytes(bytes((i * 37 + 11) % 256 for i in range(1024)), "little")
    src = "import Lean\n" + open(HARNESS).read().replace("import Lean\n", "") + \
        "\nset_option maxHeartbeats 0\nset_option maxRecDepth 100000\n"
    for name, f in FORMS.items():
        body = f
        expr = " ".join(["Nat.xor"] * 0)
        terms = [f"({f(t)})" for t in range(16)]
        acc = terms[0]
        for t in terms[1:]:
            acc = f"(Nat.xor {acc} {t})"
        src += f"def blocks_{name} (w : Nat) : Nat := {acc}\n"
        src += (f"def loop_{name} (v : Nat) : Nat → Nat → Nat := fun n acc =>\n"
                f"  Nat.rec (motive := fun _ => Nat → Nat) (fun acc => acc)\n"
                f"    (fun j ih acc => ih (Nat.xor acc (blocks_{name} (Nat.xor v j)))) n acc\n")
    names = list(FORMS)
    for rep in range(a.reps):
        for name in (names if rep % 2 == 0 else names[::-1]):
            acc = 0
            for j in reversed(range(a.iters)):
                w = v ^ j
                x = 0
                for t in range(16):
                    x ^= PY[name](w, t)
                acc ^= x
            src += f'#kbench "{rep}\\t{name}" decide {a.runs} : loop_{name} {v} {a.iters} 0 = {acc}\n'
    with tempfile.TemporaryDirectory() as tmp:
        path = os.path.join(tmp, "Extract.lean")
        open(path, "w").write(src)
        res = subprocess.run(["lake", "env", "lean", path], cwd=REPO, capture_output=True, text=True)
    rows = {}
    print("rep\tvariant\tmode\tmedian_ms\tmin_ms\theartbeats_k")
    for line in res.stdout.splitlines():
        if "KBENCH\t" in line:
            f = line.split("KBENCH\t", 1)[1].split("\t")
            print("\t".join(f[:6]))
            rows.setdefault(f[1], []).append(float(f[3]))
    if res.returncode != 0:
        print(res.stdout[-2000:] + res.stderr[-2000:], file=sys.stderr)
        sys.exit(1)
    base = min(rows["none"])
    n = a.iters * 16
    print(f"\n# per extraction (µs), net of `none`, over {n} extractions; median of the repetition medians")
    for name in names[1:]:
        med = sorted(rows[name])[len(rows[name]) // 2]
        print(f"# {name}\t{(med - base) * 1000 / n:.2f}")


if __name__ == "__main__":
    main()
