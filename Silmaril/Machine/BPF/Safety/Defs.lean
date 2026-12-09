module

public import Silmaril.Machine.BPF.Extended.Defs
public import Silmaril.Machine.BPF.Verifier.Defs

/-! # Safety certificates for the executable Extended VM -/

@[expose] public section

namespace Silmaril.Machine.BPF.Safety
open Extended ISA ISA.Extended

variable {H K σ : Type}

/-- Include all initial worlds and context words. Rule out both UB and rejection. -/
def system (cfg : Config) (p : Program H K) (env : Environment H K σ) :
    Verifier.System (State σ) where
  initial s := ∃ world ctx, s = initial world ctx
  step s t := Step cfg p env s (.next t)
  good s := ∀ reason t, ¬ Step cfg p env s (.stop (.fault reason) t)

/-- Every bounded relational run from any VM entry avoids all faults. -/
def FaultFree (p : Program H K) : Prop :=
  ∀ (σ : Type) (cfg : Config) (env : Environment H K σ) (world : World σ) (ctx : Word)
    (n : Nat) (reason : Fault) (t : State σ),
    ¬ Run cfg p env n (initial world ctx) (.stop (.fault reason) t)

/-- Lists record guaranteed initialization. The PC counts slots. -/
structure Facts where
  pc : Int
  ready : List Reg
  written : List Nat
  deriving DecidableEq

def entry : Facts := ⟨0, [1, 10], []⟩

/-- Frame zero remains writable regardless of the incoming world. -/
structure Covers (a : Facts) (s : State σ) : Prop where
  pc : a.pc = s.pc
  top : s.callers = []
  fp : s.regs 10 = some (framePointer 0)
  ready : ∀ r ∈ a.ready, ∃ w, s.regs.get r = .ok w
  writable : ∀ i, frameBase 0 ≤ i → i < frameBase 0 + frameSize → (s.world.memory i).writable
  written : ∀ i ∈ a.written, ∃ b, (s.world.memory i).byte? = some b

def Facts.source (a : Facts) : Source → Bool
  | .imm _ => true
  | .reg r => decide (r ∈ a.ready)

def Facts.advance (a : Facts) (delta : Int) : Facts := { a with pc := a.pc + delta }

def Facts.write (a : Facts) (dst : Reg) (slots : Int := 1) : Facts :=
  { a.advance slots with ready := if dst ∈ a.ready then a.ready else dst :: a.ready }

/-- A successful packet read writes R0 and invalidates R1–R5. A failed read exits. -/
def Facts.packet (a : Facts) : Facts :=
  { a.advance 1 with ready := 0 :: a.ready.filter (fun r => decide (5 < r.toNat)) }

def stackAddress (off : Off) : Word := framePointer 0 + off.signExtend 64

/-- Check the VM's effective address and entire span, with strict alignment for every config. -/
def inFrame (size : Size) (base : Reg) (off : Off) : Bool :=
  let start := (stackAddress off).toNat
  decide (base = 10 ∧ frameBase 0 ≤ start ∧ start + bytes size ≤ frameBase 0 + frameSize ∧
    start % bytes size = 0)

def locations (size : Size) (off : Off) : List Nat :=
  (List.range (bytes size)).map fun i => (stackAddress off).toNat + i

def Facts.store (a : Facts) (size : Size) (off : Off) : Facts :=
  let fresh := (locations size off).filter fun i => decide (i ∉ a.written)
  { a.advance 1 with written := fresh ++ a.written }

def Facts.canLoad (a : Facts) (size : Size) (dst base : Reg) (off : Off) : Bool :=
  decide (dst.toNat < 10) && inFrame size base off &&
    (locations size off).all fun i => decide (i ∈ a.written)

/-- Scalar values are unknown. Check both successors of each conditional jump. -/
def analyze (a : Facts) : Core → Option (List Facts)
  | .alu _ op dst src =>
    if dst.toNat < 10 ∧ (op = .mov ∨ dst ∈ a.ready) ∧ a.source src
    then some [a.write dst] else none
  | .neg _ dst | .swap _ _ dst =>
    if dst.toNat < 10 ∧ dst ∈ a.ready then some [a.write dst] else none
  | .movsx w size dst src =>
    if dst.toNat < 10 ∧ src ∈ a.ready ∧ ¬ (w = .w32 ∧ size = .w)
    then some [a.write dst] else none
  | .wide dst (.literal _) => if dst.toNat < 10 then some [a.write dst 2] else none
  | .ja off => some [a.advance (1 + off.toInt)]
  | .ja32 imm => some [a.advance (1 + imm.toInt)]
  | .jump _ _ dst src off =>
    if dst ∈ a.ready ∧ a.source src then some [a.advance (1 + off.toInt), a.advance 1]
    else none
  | .exit => if 0 ∈ a.ready then some [] else none
  | .load size dst base off =>
    if a.canLoad size dst base off then some [a.write dst] else none
  | .loadSigned size dst base off =>
    if a.canLoad (small size) dst base off then some [a.write dst] else none
  | .store size base off src =>
    if inFrame size base off ∧ a.source src then some [a.store size off] else none
  | .loadAbs .. => some [a.packet]
  | .loadInd _ src _ => if src ∈ a.ready then some [a.packet] else none
  | .localCall _ | .atomic .. | .wide .. => none

def transfer (p : Program H K) : Verifier.Transfer Facts := fun a =>
  match fetch p a.pc with
  | some (.core i) => analyze a i
  | _ => none

def check (fuel : Nat) : Verifier.Checker (Program H K) :=
  fun p => Verifier.verify entry (transfer p) fuel

def checkRanked (fuel : Nat) (rank : Facts → Nat) : Verifier.Checker (Program H K) :=
  fun p => Verifier.verify entry (Verifier.ranked rank (transfer p)) fuel

/-- Decode the entire stream with the ISA's profile and feature checks before analysis. -/
def checkBytes (order : Endian) (profile : Profile) (features : Features) (fuel : Nat) :
    Verifier.Checker (List Byte) :=
  Verifier.translated (fromBytes order profile features) (check fuel)

def checkRankedBytes (order : Endian) (profile : Profile) (features : Features)
    (fuel : Nat) (rank : Facts → Nat) : Verifier.Checker (List Byte) :=
  Verifier.translated (fromBytes order profile features) (checkRanked fuel rank)

end Silmaril.Machine.BPF.Safety
