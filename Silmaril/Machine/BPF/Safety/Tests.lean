module

import Silmaril.Machine.BPF.Safety.Thms

/-! # Executable Extended VM and ISA vectors -/

namespace Silmaril.Machine.BPF.Safety.Tests
open Extended ISA ISA.Extended

private def little := checkBytes .little .linux618 .all
private def cfg : Config := { aligned := true }
private def world (pkt : List Byte) : World Unit := { packet := pkt, shared := () }

-- R6 survives the packet load. Both branch paths copy R0 through stack memory.
private def packetCopy : List Byte :=
  [0xb7, 0x06, 0, 0, 42, 0, 0, 0,
   0x30, 0, 0, 0, 0, 0, 0, 0,
   0x15, 0, 1, 0, 0, 0, 0, 0,
   0x0f, 0x60, 0, 0, 0, 0, 0, 0,
   0x7b, 0x0a, 0xf8, 0xff, 0, 0, 0, 0,
   0x79, 0xa0, 0xf8, 0xff, 0, 0, 0, 0,
   0x95, 0, 0, 0, 0, 0, 0, 0]

private theorem accepted : checkBytes cfg.host .linux618 .all 8 packetCopy = true := by decide +kernel
example : little 4 packetCopy = false := by decide +kernel
example : checkBytes .little .linux618 .disabled 8 packetCopy = false := by decide +kernel

private def packetResult (pkt : List Byte) : Option Stop :=
  (runBytes cfg .linux618 .all packetCopy noCalls 7 (initial (world pkt))).reason?

example : packetResult [11] = some (.exit 53) := by decide +kernel
example : packetResult [0] = some (.exit 0) := by decide +kernel
example : packetResult [] = some (.exit 0) := by decide +kernel

example {σ : Type} (env : Environment Imm KfuncId σ) (w : World σ) (ctx : Word)
    (n : Nat) (e : Fault) (t : State σ) :
    ¬ RunBytes cfg .linux618 .all packetCopy env n (initial w ctx) (.stop (.fault e) t) :=
  RunBytes_noFault accepted env w ctx n e t

private def rank (a : Facts) := 7 - a.pc.toNat
private theorem ranked : checkRankedBytes .little .linux618 .all 8 rank packetCopy = true :=
  by decide +kernel

example {σ : Type} (d : Driver Imm KfuncId σ) (w : World σ) (ctx : Word) :
    ∃ n v t, runBytes cfg .linux618 .all packetCopy d n (initial w ctx) = .stop (.exit v) t :=
  checkRankedBytes_exits ranked d w ctx

-- A big-endian register move from R1 to R0. The other nibble order reads unset R0.
private def big : List Byte := [0xbf, 0x01, 0, 0, 0, 0, 0, 0, 0x95, 0, 0, 0, 0, 0, 0, 0]
example : checkBytes .big .rfc9669 .disabled 2 big = true := by decide +kernel
example : little 2 big = false := by decide +kernel

-- Decode failures, bad PC, invalid operands and an uninitialized stack read.
example : little 2 [0xb7] = false := by decide +kernel
example : little 2 [0xb7, 0, 1, 0, 0, 0, 0, 0, 0x95, 0, 0, 0, 0, 0, 0, 0] = false :=
  by decide +kernel
example : little 2 [0x05, 0, 0xfe, 0xff, 0, 0, 0, 0] = false := by decide +kernel
example : little 2 [0x95, 0, 0, 0, 0, 0, 0, 0] = false := by decide +kernel
private def uninit : List Byte :=
  [0x79, 0xa0, 0xf8, 0xff, 0, 0, 0, 0, 0x95, 0, 0, 0, 0, 0, 0, 0]

example : little 2 uninit = false := by decide +kernel
example : (runBytes cfg .linux618 .all uninit noCalls 2 (initial (world []))).reason? =
    some (.fault (.ub .unreadable)) := by decide +kernel

private def loop : List Byte := [0x05, 0, 0xff, 0xff, 0, 0, 0, 0]
example : little 1 loop = true := by decide +kernel
example : checkRankedBytes .little .linux618 .all 1 rank loop = false := by decide +kernel
example {σ : Type} (n : Nat) (d : Driver Imm KfuncId σ) (w : World σ) (ctx : Word) :
    runBytes cfg .linux618 .all loop d n (initial w ctx) = .exhausted (initial w ctx) := by
  induction n generalizing d with
  | zero => rfl
  | succ n ih => exact ih d.tail

private def core (p : List Core) : List Concrete := p.map .core
private def test (p : List Core) := check 12 (core p)
private def retZero : Core := .alu .w64 .mov 0 (.imm 0)

-- Loop closure with an input-dependent back edge.
example : test [.alu .w64 .mov 0 (.reg 1), .alu .w64 .sub 0 (.imm 1),
    .jump .w64 .ne 0 (.imm 0) (-2), .exit] = true := by decide +kernel

-- Contiguous bytes from separate stores suffice. A one-byte gap does not.
private def mixed : List Core :=
  [.store .b 10 (-512) (.imm 42), .store .b 10 (-511) (.imm 0),
   .loadSigned .h 0 10 (-512), .exit]

example : test mixed = true := by decide +kernel
example : (run cfg (core mixed) noCalls 4 (initial (world []))).reason? = some (.exit 42) :=
  by decide +kernel
example : test [.store .b 10 (-512) (.imm 1), .load .h 0 10 (-512), .exit] = false :=
  by decide +kernel
example : test [.store .w 10 (-4) (.imm 1), .store .b 10 (-2) (.imm 2),
    .load .w 0 10 (-4), .exit] = true := by decide +kernel
example : test [.store .b 10 (-513) (.imm 0), retZero, .exit] = false := by decide +kernel
example : test [.store .h 10 (-3) (.imm 0), retZero, .exit] = false := by decide +kernel
example : test [.store .b 10 0 (.imm 0), retZero, .exit] = false := by decide +kernel
example : test [.load .b 0 1 0, .exit] = false := by decide +kernel
example : test [.jump .w32 .eq 1 (.imm 0) 1, .store .w 10 (-4) (.imm 0),
    .load .w 0 10 (-4), .exit] = false := by decide +kernel

-- Wide slots, register permissions, packet clobbers and external boundaries.
example : test [.wide 0 (.literal 123), .exit] = true := by decide +kernel
example : test [retZero, .ja32 1, .wide 0 (.literal 123), .exit] = false := by decide +kernel
example : test [retZero, .ja32 2, .wide 0 (.literal 123), .exit] = true := by decide +kernel
example : test [.alu .w64 .mov 10 (.imm 0), retZero, .exit] = false := by decide +kernel
example : test [.alu .w32 .mov 0 (.reg 11), .exit] = false := by decide +kernel
example : test [.loadInd .b 1 0, .alu .w64 .mov 0 (.reg 1), .exit] = false := by decide +kernel
example : test [.loadInd .w 1 0, .neg .w64 0, .movsx .w32 .b 0 0, .swap .be .w16 0, .exit] =
    true := by decide +kernel
example : test [.localCall 1, .exit, retZero, .exit] = false := by decide +kernel
example : check 3 ([.helper 1, .core .exit] : List Concrete) = false := by decide +kernel

end Silmaril.Machine.BPF.Safety.Tests
