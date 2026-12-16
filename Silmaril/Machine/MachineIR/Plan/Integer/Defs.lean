module

public import Silmaril.Machine.MachineIR.Defs

/-!
# Symbolic integer effects on SysV AMD64

This is new Silmaril work using **Neel Krishnaswami’s** [SSA calculi](../../../../../docs/ssa/ssa-v2/README.md)
from *ssa-v2*, revision `80df7eaef18731316a51ccf036a32b6eb662b033`.

Registers and flags are Lean expressions over the entry core and bound load results.
The plan is built without consulting memory. Only its interpreter touches memory.
-/

@[expose] public section
namespace Silmaril.Machine.MachineIR.Plan.Integer
open Silmaril.X86 (Reg Flags Word Byte AluOp)
open Silmaril.X86.Features hiding State Result
open Silmaril.Process (Memory)
open MachineIR (State Stop Result Source Op)

abbrev Core := Silmaril.X86.State

/-- Success continuations see the loaded word. A locked update has a single
address and no continuation between reading and writing that location. -/
inductive Effect where
  | done (core : Core)
  | stop (reason : Stop)
  | load (address : Word) (bytes : Nat) (k : Word → Effect)
  | store (address : Word) (bytes : Nat) (value : Word) (k : Effect)
  | locked (address : Word) (bytes : Nat) (update : Word → Word) (k : Word → Effect)

/-- Sequential interpretation. A denied read or write never invokes the continuation. -/
def Effect.run : Effect → Memory → Except Stop (Core × Memory)
  | .done c, m => .ok (c, m)
  | .stop e, _ => .error e
  | .load a b k, m =>
    match X86.Ext.loadN m a b with
    | none => .error .memory
    | some x => (k x).run m
  | .store a b x k, m =>
    match X86.Ext.storeN m a b x with
    | none => .error .memory
    | some t => k.run t
  | .locked a b update k, m =>
    match X86.Ext.loadN m a b with
    | none => .error .memory
    | some x =>
      match X86.Ext.storeN m a b (update x) with
      | none => .error .memory
      | some t => (k x).run t

abbrev Summary := Core → Effect

/-- Substitute into success leaves only. Loads bind values from the then-current memory. -/
def Effect.bind (p : Effect) (f : Summary) : Effect :=
  match p with
  | .done c => f c
  | .stop e => .stop e
  | .load a b k => .load a b fun x => (k x).bind f
  | .store a b x k => .store a b x (k.bind f)
  | .locked a b u k => .locked a b u fun x => (k x).bind f

def Summary.seq (f g : Summary) : Summary := fun c => (f c).bind g

def Summary.eval (f : Summary) (s : State) : Result :=
  ((f s.cpu.core).run s.memory).map fun (c, m) => ⟨{ s.cpu with core := c }, m⟩

/-- The second argument is the fall-through RIP, also used in effective addresses. -/
abbrev Builder := Core → Word → Effect

def Builder.withLength (f : Builder) (n : Nat) : Summary :=
  fun c => f c (c.rip + BitVec.ofNat 64 n)

def finish (c : Core) (pc : Word) (flags : Flags := c.flags) : Effect :=
  .done { c with rip := pc, flags }

def read8 (src : X86.Ext8.RM8) (c : Core) (pc : Word) (k : Byte → Effect) : Effect :=
  match src with
  | .reg r => k (r.read c)
  | .mem a => .load (a.addr c pc) 1 fun x => k (x.setWidth 8)

def read16 (src : X86.Ext.RM) (c : Core) (pc : Word) (k : BitVec 16 → Effect) : Effect :=
  match src with
  | .reg r => k ((c.read r).setWidth 16)
  | .mem a => .load (a.addr c pc) 2 fun x => k (x.setWidth 16)

def alu8 (op : AluOp) (dst : X86.Ext8.BReg) (y : Byte) : Builder := fun c pc =>
  let x := dst.read c
  let t := if op = .cmp then c else dst.write c (X86.Ext.AluOp.resultN op x y)
  finish t pc (X86.Ext.AluOp.flagsN op x y)

def test8 (src : X86.Ext8.RM8) (imm : Byte) : Builder := fun c pc =>
  read8 src c pc fun x => finish c pc (X86.Ext.logicFlagsN (x &&& imm))

def move8 (dst : X86.Ext8.RM8) (src : X86.Ext8.BReg) : Builder := fun c pc =>
  match dst with
  | .reg r => finish (r.write c (src.read c)) pc
  | .mem a => .store (a.addr c pc) 1 ((src.read c).setWidth 64) (finish c pc)

def extend8 (signed : Bool) (sz : X86.Ext.Sz) (dst : Reg) (src : X86.Ext8.RM8) : Builder :=
  fun c pc => read8 src c pc fun x =>
    finish (sz.write c dst (if signed then x.signExtend sz.bits else x.setWidth sz.bits)) pc

def alu16 (op : AluOp) (dst : Reg) (src : X86.Ext.RM) : Builder := fun c pc =>
  read16 src c pc fun y =>
    let x := (c.read dst).setWidth 16
    let t := if op = .cmp then c else BaseInt.Width.w.write c dst (X86.Ext.AluOp.resultN op x y)
    finish t pc (X86.Ext.AluOp.flagsN op x y)

def shift {w : Nat} (op : X86.Ext.ShiftOp) (count : X86.Ext.Count) (x : BitVec w)
    (write : BitVec w → Core) (c : Core) (pc : Word) : Effect :=
  let k := X86.Narrow9.maskedCount count c
  if k = 0 then finish c pc
  else finish (write (op.result x k)) pc (X86.Narrow9.shiftFlagsN op x k c.flags)

def shift16 (op : X86.Ext.ShiftOp) (dst : Reg) (count : X86.Ext.Count) : Builder := fun c pc =>
  shift op count ((c.read dst).setWidth 16) (BaseInt.Width.w.write c dst) c pc

def rotate8 (op : X86.Ext.ShiftOp) (dst : X86.Ext8.BReg) (count : X86.Ext.Count) : Builder :=
  fun c pc => shift op count (dst.read c) (dst.write c) c pc

def carry {w : Nat} (sub : Bool) (x y : BitVec w) (write : BitVec w → Core)
    (c : Core) (pc : Word) : Effect :=
  match c.flags.carry with
  | none => .stop (.flag .b)
  | some b =>
    finish (write (X86.Ext9.carryResult sub x y b)) pc (X86.Ext9.carryFlags sub x y b)

def carry8 (sub : Bool) (y : Byte) : Builder := fun c pc =>
  carry sub ((c.read .rax).setWidth 8) y (X86.Ext8.BReg.write c (.low .rax)) c pc

/-- Source read precedes the check of CF. -/
def carryR (sz : X86.Ext.Sz) (sub : Bool) (dst : Reg) (src : X86.Ext.RM) : Builder := fun c pc =>
  let k := fun y => carry sub (sz.read c dst) y (sz.write c dst) c pc
  match src with
  | .reg r => k (sz.read c r)
  | .mem a => .load (a.addr c pc) sz.bytes fun x => k (x.setWidth sz.bits)

/-- The listing lane makes ZF undefined, unlike the BaseInt lane. -/
def bt (sz : X86.Ext.Sz) (dst src : Reg) : Builder := fun c pc =>
  let bit := (sz.read c dst).getLsbD ((sz.read c src).toNat % sz.bits)
  finish c pc ⟨some bit, none, none, none, none, none⟩

def bitReg (sz : BaseInt.Width) (op : BaseInt.BtOp) (dst : Reg) (src : BaseInt.BtSrc) :
    Builder := fun c pc =>
  let k := (match src with
    | .reg r => (sz.read c r).toNat
    | .imm i => i.toNat) % sz.bits
  let x := sz.read c dst
  let flags := BaseInt.btFlags c.flags (x.getLsbD k)
  match op.modify x k with
  | none => finish c pc flags
  | some v => finish (sz.write c dst v) pc flags

def bitMem (sz : BaseInt.Width) (op : BaseInt.BtOp) (dst : X86.Ext.Mem) (imm : Byte) :
    Builder := fun c pc =>
  let a := dst.addr c pc
  let k := imm.toNat % sz.bits
  .load a sz.bytes fun w =>
    let x := w.setWidth sz.bits
    let endPlan := finish c pc (BaseInt.btFlags c.flags (x.getLsbD k))
    match op.modify x k with
    | none => endPlan
    | some v => .store a sz.bytes (v.setWidth 64) endPlan

def doubleShift (sz : BaseInt.Width) (left : Bool) (dst src : Reg) (count : BaseInt.ShdCount) :
    Builder := fun c pc =>
  let k := (count.raw c).toNat % (if sz = .q then 64 else 32)
  let x := sz.read c dst
  if k = 0 then finish (sz.write c dst x) pc c.flags
  else if sz.bits < k then .stop .outsideModel
  else
    let v := BaseInt.shdResult left x (sz.read c src) k
    finish (sz.write c dst v) pc (BaseInt.shdFlags left x v k)

def small (i : MachineIR.Small) : Builder := fun c pc =>
  match i with
  | .negAcc sz =>
    let x := (c.read .rax).setWidth sz.bits
    let v := (c.read .rax &&& ~~~(X86.Ext.narrowMask sz)) ||| (-x).setWidth 64
    finish (c.write .rax v) pc (X86.Ext.negFlagsN x)
  | .cmovne16 dst src =>
    read16 (.mem src) c pc fun x =>
      match c.flags.zero with
      | none => .stop (.flag .ne)
      | some true => finish c pc
      | some false => finish (BaseInt.Width.w.write c dst x) pc
  | .movsx16 dst src =>
    read8 (.mem src) c pc fun x => finish (BaseInt.Width.w.write c dst (x.signExtend 16)) pc

/-- Even OR with zero has a write access and flag effects. -/
def lockOr (sz : X86.Ext.Sz) (dst : X86.Ext.Mem) (imm : BitVec 32) : Builder := fun c pc =>
  let value := fun x : Word => x.setWidth sz.bits ||| imm.signExtend sz.bits
  .locked (dst.addr c pc) sz.bytes (fun x => (value x).setWidth 64)
    fun x => finish c pc (X86.Ext.logicFlagsN (value x))

/-- Register and RIP update after a successful element. -/
def advance (i : X86.Str9D.Str) (c : Core) (pc : Word) : Core :=
  let delta := BitVec.ofNat 64 i.width
  let t := if i.src then c.write .rsi (c.read .rsi + delta) else c
  let t := t.write .rdi (c.read .rdi + delta)
  let rest := c.read .rcx - 1
  let t := if i.rep then t.write .rcx rest else t
  { t with rip := if i.rep ∧ rest ≠ 0 then c.rip else pc }

/-- One forward element. Count zero bypasses both accesses. A remaining count
keeps RIP unchanged so the next checked step fetches the instruction again. -/
def string (i : X86.Str9D.Str) : Builder := fun c pc =>
  if i.rep ∧ c.read .rcx = 0 then finish c pc
  else
    let put := fun v => Effect.store (c.read .rdi) i.width v (.done (advance i c pc))
    if i.src then .load (c.read .rsi) i.width put
    else put (((c.read .rax).setWidth (8 * i.width)).setWidth 64)

def ext8 : X86.Ext8.New → Option Builder
  | .aluI op (.reg dst) imm => some (alu8 op dst imm)
  | .mov dst src => some (move8 dst src)
  | .movx sx sz dst src => some (extend8 sx sz dst src)
  | _ => none

def ext9 : X86.Ext9.New → Option Builder
  | .testI8 src imm => some (test8 src imm)
  | .alu16R op dst src => some (alu16 op dst src)
  | .adcR sz sub dst src => some (carryR sz sub dst src)
  | .bt sz dst src => some (bt sz dst src)
  | _ => none

def integer : X86.Str9FsXN.Instr → Option Builder
  | .base (.base (.str9 (.ext9 (.ext8 (.new i))))) => ext8 i
  | .base (.base (.str9 (.ext9 (.new i)))) => ext9 i
  | .base (.base (.str9 (.str .repMovsq))) => some (string .repMovsq)
  | .base (.base (.str9 (.str .repStosq))) => some (string .repStosq)
  | .base .stosd => some (string .repStosd)
  | .base (.base (.new (.atomic (.lockAluI sz .or dst imm)))) => some (lockOr sz dst imm)
  | .narrow (.shift16 op (.reg dst) count) => some (shift16 op dst count)
  | .narrow (.rot8 op (.reg dst) count) => some (rotate8 op dst count)
  | .narrow (.adc8A sub y) => some (carry8 sub y)
  | _ => none

def baseInt : BaseInt.Instr → Option Builder
  | .bit sz op (.reg r) src => some (bitReg sz op r src)
  | .bit sz op (.mem a) (.imm k) => some (bitMem sz op a k)
  | .shd sz left (.reg r) src k => some (doubleShift sz left r src k)
  | _ => none

/-- Decline other lanes and BIR. There is no fallback instruction executor in a plan. -/
def summarize : Op → Option Summary
  | .prim (.int i) n => (integer i).map (·.withLength n)
  | .prim (.baseInt i) n => (baseInt i).map (·.withLength n)
  | .prim (.small i) n => some ((small i).withLength n)
  | .prim (.stringOp i) n => some ((string i).withLength n)
  | _ => none

/-- Success of both exact-slice compilation and symbolic lowering. -/
def covered (bytes : List Byte) : Bool := ((MachineIR.compile bytes).bind summarize).isSome

/-- A partial interpreter for MachineIR's ordered list of rewrite backends. -/
def backend (op : Op) : Option (State → Result) := (summarize op).map Summary.eval

/-- Locked OR of zero into the 64-bit word at RSP. -/
def stackOr : MachineIR.Row :=
  ⟨[0xf0, 0x48, 0x83, 0x0c, 0x24, 0],
   .prim (.int (.base (.base (.new (.atomic (.lockAluI .q .or (.ofReg .rsp none 0) 0)))))) 6⟩

/-- No change to the value stored. The write permission check and the
logical flag update still take place. -/
def stackPlan : Summary := fun c =>
  .locked (c.read .rsp) 8 id fun v => finish c (c.rip + 6) (X86.Ext.logicFlagsN v)

end Silmaril.Machine.MachineIR.Plan.Integer
