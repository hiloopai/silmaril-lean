# Logical x86 instruction-pointer addition

`X86ISA::ADD-TO-*IP$INLINE/4` computes the ACL2 object sum
`BINARY-+` of the supplied pointer and delta. It returns an ACL2
list of two elements. Success contains NIL and the sum. Failure
contains a named diagnostic list and integer zero. The equality
uses the actual translated lambdas, arithmetic, IF, CONS, and the
quoted singleton containing zero.
[Pinned addition source][add] · [Translated bodies and observations][fixture]

| Mode | Success condition | Failure flag payload |
| --- | --- | --- |
| Integer 0 | The sum is an integer in the half-open interval `[-2^47, 2^47)` | `:NON-CANONICAL-INSTRUCTION-POINTER`, sum |
| Integer 1 | ACL2 logical comparison puts the sum between zero and the fixed CS limit, inclusive | `:OUT-OF-SEGMENT-INSTRUCTION-POINTER`, fixed limit, sum |
| Every other object | The result is a failure | `:UNIMPLEMENTED-PROC-MODE`, original mode |

The compatibility branch reads CS at index 1 through
`SEG-HIDDEN-LIMITI`, whose generated logical body calls
`XR :SEG-HIDDEN-LIMIT index state`. The sparse record has an unsigned
32-bit field predicate and an integer-zero default. Rejected records
read zero. The query applies the same `LOGHEAD 32` interpretation
used by the checked pointer read before comparing with the limit.
The logical addition and comparison accept every standard object.
For example, a rational or complex-rational sum within the logical
segment bounds can succeed in mode 1.
[Field declaration][limit] · [Reused width conversion](acl2-x86-read-ip.md) ·
[Lean equations][thms]

The canonical address recognizer calls the certified signed-byte body
at width 48. The proof checks its half-open integer-range body and
the power used to form both endpoints. The same arithmetic
interpretation satisfies the certified recursive `EXPT` equation
at base 2 and every natural exponent. The signed-byte body reaches
it at exponent 47, with the base and predecessor expressions
checked in the translated source. The power proof is scoped to
that base and exponent domain.
[Canonical recognizer][canonical] · [Signed byte and integer range][signed] · [Power definition][expt]

## Frontier and scope

Only `X86ISA::ADD-TO-*IP$INLINE/4` leaves the frontier, reducing it
from 9 to 8. The step and run equations and `X86-RUN-HALTED` retain
their all-object domain with the remaining bindings supplied. The
proof covers the logical arithmetic query and its selected helpers.
Instruction execution and raw stobj correspondence are outside this
scope.
[Exact Lean frontier][frontier]

## Reproduce

Use the pinned ACL2 8.7 checkout and certified x86isa books with
`X86ISA_EXEC=nil` from the [certification instructions](acl2-x86isa.md#reproduce).
The native exporter evaluates the certified translated addition body
in a lexical alist of ordinary objects. Observations include both
signed endpoints, one-past sums, both segment endpoints, rational
and complex inputs, malformed records and modes, and atomic bad
tails. The checker verifies the exact bodies and signatures against
the pinned closure and the segment-limit metadata against the
checked logical schema.

```sh
work=$(mktemp -d)
python3 -I tools/acl2-x86isa/check_add_ip.py --checkout "$acl2_source" --emit "$work/first.json"
python3 -I tools/acl2-x86isa/check_add_ip.py --checkout "$acl2_source" --emit "$work/second.json"
cmp "$work/first.json" "$work/second.json"
cmp "$work/first.json" corpus/acl2/x86-add-ip/acl2-8.7.json
python3 -I tests/acl2/check_frontier_dependencies.py
PYTHONSAFEPATH=1 make check CHECK_TARGETS='+Silmaril.Logic.ACL2.X86Run.WithStep.Frontier.Tests +Silmaril.Logic.ACL2.X86Run.WithStep.Tests +Silmaril.Logic.ACL2.X86Step.Tests'
python3 -I tools/acl2-x86isa/check_closure_dependencies.py --lean
```

[add]: https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/x86isa/machine/decoding-and-spec-utils.lisp#L201
[limit]: https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/x86isa/machine/state.lisp#L370
[canonical]: https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/x86isa/machine/application-level-memory.lisp#L120
[signed]: https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/axioms.lisp#L16670-L16716
[expt]: https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/axioms.lisp#L9073-L9085
[fixture]: ../../../corpus/acl2/x86-add-ip/acl2-8.7.json
[thms]: ../../../Silmaril/Logic/ACL2/X86Run/WithStep/AddIp/Thms.lean
[frontier]: ../../../Silmaril/Logic/ACL2/X86Run/WithStep/Frontier/Thms.lean
