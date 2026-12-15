module

public import Silmaril.X86.Bir9.X.Defs

/-! Well-formed integer SSA summaries. BIR numbers effect results from zero.
The check is independent of the lifter. In particular a forward reference
must never pick up the default zero of `Bir9.E.den`. -/

@[expose] public section
namespace Silmaril.Machine.MachineIR.Scope
open Silmaril.X86.Bir9

def width (w : Nat) : Bool := w == 8 || w == 16 || w == 32 || w == 64

/-- Only the first `n` result slots are in scope. The integer sublanguage
cannot read or write XMM registers. -/
def word (n : Nat) : E → Bool
  | .reg _ | .rip | .fs | .imm _ => true
  | .v i => i < n
  | .xmm .. => false
  | .add a b | .sub a b | .merge _ a b => word n a && word n b
  | .shl a k => k < 64 && word n a
  | .bswap _ a => word n a
  | .zext w a | .sext w a | .neg w a | .not w a | .signmask w a | .bitcount _ w a =>
    width w && word n a
  | .alu w _ a b | .mul w a b | .shift w _ a b => width w && word n a && word n b
  | .sel a b c | .xop _ a b c => word n a && word n b && word n c

def flags (n : Nat) : F → Bool
  | .entry | .undef => true
  | .alu w _ a b | .test w a b | .imul w a b => width w && word n a && word n b
  | .logic w a | .neg w a | .bitcount _ w a => width w && word n a
  | .inc w a old | .dec w a old => width w && word n a && flags n old
  | .shift w _ a b old => width w && word n a && word n b && flags n old
  | .bt a b old => word n a && word n b && flags n old
  | .xop _ a b c => word n a && word n b && word n c

def stmt (n : Nat) : Stmt → Bool
  | .load k a => width (8 * k) && word n a
  | .store k a b => width (8 * k) && word n a && word n b
  | .push a b => word n a && word n b
  | .pop a => word n a
  | .cond _ f => flags n f
  | .trap => true
  | .align a k => k == 16 && word n a
  | .chk _ a b c => word n a && word n b && word n c

def next (n : Nat) : Stmt → Nat
  | .load .. | .pop .. | .cond .. => n + 1
  | .store .. | .push .. | .trap | .align .. | .chk .. => n

def outputs (b : Block) (n : Nat) : Bool :=
  b.xmm.isEmpty && decide (b.regs.map Prod.fst).Nodup &&
    b.regs.all (fun p => word n p.2) && flags n b.flags && word n b.rip

def check (b : Block) : List Stmt → Nat → Bool
  | [], n => outputs b n
  | s :: ss, n => stmt n s && check b ss (next n s)

def block (b : Block) : Bool := check b b.stmts 0

end Silmaril.Machine.MachineIR.Scope
