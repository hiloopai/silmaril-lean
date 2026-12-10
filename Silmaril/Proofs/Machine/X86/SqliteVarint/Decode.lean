module

public import Silmaril.Proofs.Machine.X86.SqliteVarint.Path

public section

namespace Silmaril.Proofs.Machine.X86.SqliteVarint

open Silmaril.X86 Silmaril.X86.SqliteVarint
open Silmaril.Machine.Ghidra.Varint
open Silmaril.Process (Memory)

set_option maxRecDepth 20000

theorem d192 : instruction codecImage 192 = some (.aluI8 .q .cmp (.reg .rsi) 127, 4) := rfl
theorem d196 : instruction codecImage 196 = some (.jcc8 .be 50, 2) := rfl
theorem d198 : instruction codecImage 198 = some (.aluI .q .cmp (.reg .rsi) 16383, 7) := rfl
theorem d205 : instruction codecImage 205 = some (.jcc8 .be 9, 2) := rfl
theorem d216 : instruction codecImage 216 = some (.mov .q (.reg .rax) .rsi, 3) := rfl
theorem d219 : instruction codecImage 219 = some (.aluI8 .d .and (.reg .rsi) 127, 3) := rfl
theorem d222 : instruction codecImage 222 = some (.shift .q .shr (.reg .rax) (.imm 7), 4) := rfl
theorem d226 : instruction codecImage 226 = some (.store .b (addr .rdi 1) .rsi, 4) := rfl
theorem d230 : instruction codecImage 230 = some (.aluI8 .d .or (.reg .rax) 128, 3) := rfl
theorem d233 : instruction codecImage 233 = some (.store .b (addr .rdi) .rax, 2) := rfl
theorem d235 : instruction codecImage 235 = some (.movI32 .rax 2, 5) := rfl
theorem d240 : instruction codecImage 240 = some (.ret, 1) := rfl
theorem d248 : instruction codecImage 248 = some (.store .b (addr .rdi) .rsi, 3) := rfl
theorem d251 : instruction codecImage 251 = some (.movI32 .rax 1, 5) := rfl
theorem d256 : instruction codecImage 256 = some (.ret, 1) := rfl
theorem d272 : instruction codecImage 272 = some (.movx true .q .b .rax (addr .rdi), 4) := rfl
theorem d276 : instruction codecImage 276 = some (.mov .q (.reg .rcx) .rsi, 3) := rfl
theorem d279 : instruction codecImage 279 = some (.movI32 .rdx 1, 5) := rfl
theorem d284 : instruction codecImage 284 = some (.test8 (.reg .rax) .rax, 2) := rfl
theorem d286 : instruction codecImage 286 = some (.jcc .ns 251, 6) := rfl
theorem d292 : instruction codecImage 292 = some (.movx true .d .b .rdx (addr .rdi 1), 4) := rfl
theorem d296 : instruction codecImage 296 = some (.movx false .d .b .rax (.reg .rax), 3) := rfl
theorem d299 : instruction codecImage 299 = some (.test8 (.reg .rdx) .rdx, 2) := rfl
theorem d301 : instruction codecImage 301 = some (.jcc .ns 245, 6) := rfl
theorem d543 : instruction codecImage 543 = some (.mov .q (addr .rcx) .rax, 3) := rfl
theorem d546 : instruction codecImage 546 = some (.mov .d (.reg .rax) .rdx, 2) := rfl
theorem d548 : instruction codecImage 548 = some (.ret, 1) := rfl
theorem d552 : instruction codecImage 552 = some (.shift .d .shl (.reg .rax) (.imm 7), 3) := rfl
theorem d555 : instruction codecImage 555 = some (.aluA .d .and 0x3f80, 5) := rfl
theorem d560 : instruction codecImage 560 = some (.alu .d .or (.reg .rax) .rdx, 2) := rfl
theorem d562 : instruction codecImage 562 = some (.movI32 .rdx 2, 5) := rfl
theorem d567 : instruction codecImage 567 = some (.mov .q (addr .rcx) .rax, 3) := rfl
theorem d570 : instruction codecImage 570 = some (.mov .d (.reg .rax) .rdx, 2) := rfl
theorem d572 : instruction codecImage 572 = some (.ret, 1) := rfl

end Silmaril.Proofs.Machine.X86.SqliteVarint
