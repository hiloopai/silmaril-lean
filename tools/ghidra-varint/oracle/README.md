# SQLite length on REMS Sail x86

The oracle starts at `x86_fetch_decode_execute` in the
[ACL2-derived Sail snapshot](https://github.com/rems-project/sail-x86-from-acl2/tree/0c6c023dccc7c20d8d9dbfc481f01d9bb49d62bf/model).
It fetches [the 33 bytes](../length.hex) at RIP zero. Their decoded SHA-256 is
`dfc3f00883926a730c471575e548128850d6ca6c0d41d5c749a6f7296262ae1d`.
There is no p-code, disassembler or length specification in the oracle.

## Rebuild and run

On x86-64 Linux with curl, tar, gcc, GMP and zlib development headers and
Python 3, choose a **new** directory outside the checkout.

```sh
tools/ghidra-varint/oracle/build.sh /tmp/sail-length
```

[build.sh](build.sh) verifies both source and binary archives before unpacking.
The [Sail 0.20.3 binary](https://github.com/rems-project/sail/releases/tag/0.20.3-binary)
identifies compiler revision `60695b1ea377048f0adc39c62671cd099b2ed9f6` and
includes Z3 4.13.0 for Sail type checking. The compiler emits upstream
warnings, saved in `sail.log`. [generated.sha256](generated.sha256) pins the
adapted prelude and the entire generated C and header. An absolute
`ORACLE_ARCHIVES` path can supply the same two archives offline. The
reference host uses Debian GCC 14.2.0-19, GMP 6.3.0 and Python 3.13.5.
Upstream sources and generated C stay in the build directory.

## Memory and retirement

At the final byte lookup in `prelude.sail`'s `rb`, pass the original access
tag to the memory adapter before `memi` erases it. All address checks, byte
assembly, decoding and instruction functions remain upstream. The model uses
64-bit mode and application view. Fetch (`:X`) reads immutable code and data
(`:R`) reads a separate byte map. The eight stack bytes at RSP 8 deliberately
overlap *numerically* with code. Entry RSP is 8 modulo 16 and post-pop RSP is
16. This is an abstract address space with readable low addresses.

[The concrete driver](run.c) checks model status before and after each call,
rejects exceptions, missing bytes, untagged reads and stores, and stops
immediately after a successful C3 step with eight data reads, the popped RIP
and updated RSP. It does not fetch the caller's next instruction. It avoids
the upstream halt wrapper, which catches errors and returns a count.
An untaken short branch reads only its opcode. The SIB NOP at 11 consumes
five code bytes and reads no data. [Tests](test_run.py) check both returns,
all digit boundaries, stopped states, incomplete stacks, noncanonical
targets and fuel exhaustion. Concrete executions cover only the C runtime's
choice of undefined values and the sampled inputs.
