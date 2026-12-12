# sail-arm-derived definitions

Parts of the AArch64 model under `Silmaril/Machine/AArch64/` follow clauses of the Sail Arm
model, [rems-project/sail-arm](https://github.com/rems-project/sail-arm), at revision
[`329d5009fe33afcf6fa2cda0e52c1c1ed3d8a1d8`](https://github.com/rems-project/sail-arm/tree/329d5009fe33afcf6fa2cda0e52c1c1ed3d8a1d8),
model `arm-v9.4-a/src/`. Each such module says in its header which sail-arm clauses it
follows. The first is `Silmaril/Machine/AArch64/Instr/Defs.lean`: the fields of its
`addSubShifted`, `condSelect`, `logicalShifted`, `compareBranch`, `moveWide` and
`addSubImm` constructors follow the arguments of the shared execute functions for those
instructions in `instrs64.sail`. For `addSubImm` the fields `imm12` and `shift12` are kept
in place of Sail's argument `imm`, and Sail's `setflags` and `sub_op` are folded into
`AddSubImmOp`.

[LICENSE](LICENSE) is the exact upstream licence of that model at that revision: the
sail-arm models are distributed under the BSD 3-Clause Clear licence, copyright the
contributors listed there.

The definitions are handwritten from the Arm A64 ISA XML (2026-09) and the Arm Architecture
Reference Manual (DDI 0487 M.d); sail-arm was used for their structure and to cross-check
them. No generated Sail code is included, and the correspondence of these definitions with
the Sail model or with Arm's ASL is not part of this repository.
