# One x86-64 ADD instruction

Import `Silmaril.Machine.X86.SailAdd8.Thms`. The namespace is
`Silmaril.Machine.X86.SailAdd8`. Build with
`lake build --wfail +Silmaril.Machine.X86.SailAdd8.Thms`.

## What the theorems compare

The guard is the unprefixed register form `00 c1` in 64-bit mode.
ModR/M is `11 000 001`, so CL is the destination and AL the source.
The [kernels](Defs.lean) take the two selected bytes in that order.
Each returns an `Observation` containing the result and six defined
arithmetic flags. Tiny also takes incoming AF. The interface has no
inputs for other encodings, faults, undefined values or memory effects.

The [theorems](Thms.lean) establish three separate facts.

* `shina_eq_rems` compares the two handwritten Lean fragments on every
  byte pair. `tiny_flags` describes the two fields that can differ.
  `tiny_eq_shina_iff` and `tiny_eq_rems_iff` characterize equality by
  `AgreementDomain`. The carry out of bit 7, carry out of bit 3 and
  incoming AF must all coincide.
* `decode_ext8` checks the exact bytes, form and length in Silmaril's
  decoder. `Observation.write` replaces CL and the arithmetic flags,
  preserving RCX bits 63–8 and every other GPR.
* `shina_flags_eq_addFlagsN` and `exec_ext8` connect the observation
  to Silmaril's execution of the decoded form. It advances RIP by two
  modulo 2⁶⁴ and returns the same memory. Fetch and permissions are
  outside this theorem.

## Pinned Sail clauses

These paths identify the specialization used in the transcription.
The decoder and register paths document the guard. No Sail syntax,
generated code or proof of source reachability is included.
The [upstream notices](NOTICE) accompany the handwritten adaptations.

### Shina

* [`decode_execute`](https://github.com/shina-lab/sail-x86/blob/1829cb6ecc5f924b0fd920582953a2402357a12a/model/insn_dispatch.sail#L920-L929) selects
  [`opcode_to_alu` and column 0 of `dispatch_alu_opcode`](https://github.com/shina-lab/sail-x86/blob/1829cb6ecc5f924b0fd920582953a2402357a12a/model/insn_dispatch.sail#L74-L101).
  [`fetch_modrm`](https://github.com/shina-lab/sail-x86/blob/1829cb6ecc5f924b0fd920582953a2402357a12a/model/insn_modrm.sail#L412-L415) yields
  [`GPRRef` index 0](https://github.com/shina-lab/sail-x86/blob/1829cb6ecc5f924b0fd920582953a2402357a12a/model/operands.sail#L258-L265) and
  [`RM_reg` index 1](https://github.com/shina-lab/sail-x86/blob/1829cb6ecc5f924b0fd920582953a2402357a12a/model/insn_modrm.sail#L340-L352) with no REX.
* [`exec_alu_rm_reg`](https://github.com/shina-lab/sail-x86/blob/1829cb6ecc5f924b0fd920582953a2402357a12a/model/insn_alu.sail#L55-L62) reads the
  [byte registers](https://github.com/shina-lab/sail-x86/blob/1829cb6ecc5f924b0fd920582953a2402357a12a/model/regs.sail#L52-L79) and writes back the
  [`alu_compute(ALU_ADD)` result](https://github.com/shina-lab/sail-x86/blob/1829cb6ecc5f924b0fd920582953a2402357a12a/model/insn_alu.sail#L9-L16).
  [`update_flags_add`](https://github.com/shina-lab/sail-x86/blob/1829cb6ecc5f924b0fd920582953a2402357a12a/model/rflags.sail#L127-L139) uses 9- and 5-bit sums
  and sign-bit XORs. [`update_SF_ZF_PF` and `compute_PF`](https://github.com/shina-lab/sail-x86/blob/1829cb6ecc5f924b0fd920582953a2402357a12a/model/rflags.sail#L87-L105)
  use widened subtraction for ZF and three XOR folds for PF.

### REMS ACL2-derived Sail snapshot

* [`one_byte_opcode_execute`, opcode 0](https://github.com/rems-project/sail-x86-from-acl2/blob/0c6c023dccc7c20d8d9dbfc481f01d9bb49d62bf/model/step.sail#L152-L162) calls
  [`x86_add_adc_sub_sbb_or_and_xor_cmp_test_e_g`](https://github.com/rems-project/sail-x86-from-acl2/blob/0c6c023dccc7c20d8d9dbfc481f01d9bb49d62bf/model/arith_and_logic.sail#L26-L50)
  with operation 0. [Register-direct ModR/M](https://github.com/rems-project/sail-x86-from-acl2/blob/0c6c023dccc7c20d8d9dbfc481f01d9bb49d62bf/model/decoding_and_spec_utils.sail#L781-L819)
  uses [`rgfi_size` and `write_rgfi_size`](https://github.com/rems-project/sail-x86-from-acl2/blob/0c6c023dccc7c20d8d9dbfc481f01d9bb49d62bf/model/register_readers_and_writers.sail#L225-L247)
  at width **one byte**.
* [`gpr_arith_logic_spec`](https://github.com/rems-project/sail-x86-from-acl2/blob/0c6c023dccc7c20d8d9dbfc481f01d9bb49d62bf/model/arith_and_logic_spec.sail#L92-L97) selects
  [`gpr_arith_logic_spec_1`](https://github.com/rems-project/sail-x86-from-acl2/blob/0c6c023dccc7c20d8d9dbfc481f01d9bb49d62bf/model/arith_and_logic_spec.sail#L9-L11) and
  [`gpr_add_spec_1`](https://github.com/rems-project/sail-x86-from-acl2/blob/0c6c023dccc7c20d8d9dbfc481f01d9bb49d62bf/model/add_spec.sail#L3-L18). The Lean kernel uses the
  unsigned sum in [0, 510] and signed sum in [−256, 254] directly.
  Both fit the respective nine-bit intermediates. The flag clauses test
  [unsigned and signed fit](https://github.com/rems-project/sail-x86-from-acl2/blob/0c6c023dccc7c20d8d9dbfc481f01d9bb49d62bf/model/rflags_spec.sail#L19-L59),
  [zero and population-count parity](https://github.com/rems-project/sail-x86-from-acl2/blob/0c6c023dccc7c20d8d9dbfc481f01d9bb49d62bf/model/rflags_spec.sail#L86-L102),
  [sign and low-nibble carry](https://github.com/rems-project/sail-x86-from-acl2/blob/0c6c023dccc7c20d8d9dbfc481f01d9bb49d62bf/model/rflags_spec.sail#L135-L177).
  The zero undefined mask selects the defined branches of
  [`write_user_rflags`](https://github.com/rems-project/sail-x86-from-acl2/blob/0c6c023dccc7c20d8d9dbfc481f01d9bb49d62bf/model/register_readers_and_writers.sail#L550-L614).

### REMS Tiny x86

* [`fetch_execute`](https://github.com/rems-project/sail-tiny-x86/blob/229bd8448937042baa51b0a2d14bc437929b0dce/tiny-x86.sail#L5-L20) calls
  [`decode`, `decode_prefix` and `decode_instruction`](https://github.com/rems-project/sail-tiny-x86/blob/229bd8448937042baa51b0a2d14bc437929b0dce/decode.sail#L459-L506).
  The [`decode_one_byte_instruction(0x00,…)` clause](https://github.com/rems-project/sail-tiny-x86/blob/229bd8448937042baa51b0a2d14bc437929b0dce/tiny-x86.sail#L681-L687)
  uses [`get_Eb_Gb_operands`, `decode_2_rm_operands` and G](https://github.com/rems-project/sail-tiny-x86/blob/229bd8448937042baa51b0a2d14bc437929b0dce/decode.sail#L338-L386)
  with [`wrap_reg` and E](https://github.com/rems-project/sail-tiny-x86/blob/229bd8448937042baa51b0a2d14bc437929b0dce/decode.sail#L256-L279). The selected
  [`ast` constructor](https://github.com/rems-project/sail-tiny-x86/blob/229bd8448937042baa51b0a2d14bc437929b0dce/decode.sail#L1-L15) is
  `ADD(false, 8, rm_REG(REG_NORMAL(1)), rmi_REG(REG_NORMAL(0)))`.
* [`execute(ADD(…))`](https://github.com/rems-project/sail-tiny-x86/blob/229bd8448937042baa51b0a2d14bc437929b0dce/tiny-x86.sail#L657-L679) checks operands and
  LOCK, then uses [`read_operand` and `write_operand`](https://github.com/rems-project/sail-tiny-x86/blob/229bd8448937042baa51b0a2d14bc437929b0dce/operands.sail#L57-L122),
  [`GPRs`, `rflags_type`, `read_GPR` and `write_GPR`](https://github.com/rems-project/sail-tiny-x86/blob/229bd8448937042baa51b0a2d14bc437929b0dce/registers.sail#L34-L109).
  [`update_rflags_add`](https://github.com/rems-project/sail-tiny-x86/blob/229bd8448937042baa51b0a2d14bc437929b0dce/registers.sail#L206-L214) sets
  [SF and OF](https://github.com/rems-project/sail-tiny-x86/blob/229bd8448937042baa51b0a2d14bc437929b0dce/registers.sail#L115-L150), CF, ZF, then calls
  [`update_aux_carry_flag_add`](https://github.com/rems-project/sail-tiny-x86/blob/229bd8448937042baa51b0a2d14bc437929b0dce/registers.sail#L161-L174), which
  writes **CF again**. AF is untouched. [PF toggles for each set bit](https://github.com/rems-project/sail-tiny-x86/blob/229bd8448937042baa51b0a2d14bc437929b0dce/registers.sail#L176-L192).
  The Lean record update preserves the overwrite and observes only final values.

## Example and translation boundary

The [OpenSSL 3.5.9 assembly](../../../../corpus/variants/openssl/3.5.9/asm/x86_64/Og/generated/crypto/rc4/rc4-x86_64.s#L49-L51)
has `addb %al,%cl` at `.Loop8_warmup`.
Source SHA-256 is `412f6f0eb20f94c1b2ad250c8197b1aba1bcb6960347ae0e0874c444b7426413`.
With GNU binutils 2.44, this instruction occupies offsets [0x73, 0x75).
A Unicorn 2.1.4 replay from RC4 entry with length 23, identity word table,
indices (0, 15) and capability bit 30 clear reached it after 30 instructions.
`counterexample` checks the resulting helper inputs (CL=15, AL=1, AF=0).
The next instruction loads from memory. The replay is empirical evidence
for the example input only. No reachability or program equivalence is proved.

A later importer can use the Sail source core in #10268 to type decreasing
bit vectors and slices under a fixed width assignment. It must also resolve
overloads and scattered clauses, model register references, ordered writes
and the parity loop, then prove that source evaluation projects to each
kernel. Fetch, exceptions, retirement and compiler simulation require
separate arguments. See the [Sail manual](https://www.cl.cam.ac.uk/~pes20/sail/manual.pdf),
§§4.2, 4.5, 5.3–5.5 and 6.7–6.8.
