module

public import Silmaril.Wasm.Execution.ForthEngine.Builtin.Commit.Defs
public import Silmaril.Wasm.Execution.ForthEngine.Words.Link
public import Silmaril.Wasm.Execution.Core.Entry.Defs

/-! # Invoking a linked word on a resident stack slice -/

@[expose] public section
namespace Silmaril.Wasm.Execution.ForthEngine.Builtin.Invoke

open Core Numerics

variable {H : Type}

/-- Read the top input cells and pass the deepest one as Wasm parameter zero. -/
def args (im : Image) (sig : Words.Signature) : List Val :=
  Words.operands (Read.cells (im (.hdr .sp) - BitVec.ofNat 32 sig.inputs) im sig.inputs)

/-- A real finite invocation at a resolved Core address, including its entire
post-call store. The provider runs in its own captured module. -/
def Returns (P : Profile) (host : HostSemantics H) (s : Store H) (im : Image)
    (a : Nat) (sig : Words.Signature) (u : Store H) (raw : Result) : Prop :=
  Entry.Finishes P host (invoke s a (args im sig)) ⟨u, {}, raw.toAdmin⟩ raw

/-- Isolation of the caller plus the result ABI. A provider may modify
unrelated resources even on a trap or throw. -/
def Post (vm : ModuleInst) (s u : Store H) (sig : Words.Signature) (raw : Result) : Prop :=
  Words.Preserves vm s u ∧
  ∀ vs, raw = .values vs → ∃ ys, vs = Words.operands ys ∧ ys.length = sig.outputs

/-- A sufficient contract for reflecting all finite outcomes at this input.
It does not assert termination. -/
def Conforms (P : Profile) (host : HostSemantics H) (s : Store H) (f : Frame)
    (im : Image) (a : Nat) (sig : Words.Signature) : Prop :=
  ∀ u raw, Returns P host s im a sig u raw → Post f.module s u sig raw

/-- A reusable contract for any input of the declared arity in this store. -/
def Contract (P : Profile) (host : HostSemantics H) (s : Store H) (vm : ModuleInst)
    (a : Nat) (sig : Words.Signature) : Prop :=
  ∀ (xs : List Cell) (u : Store H) (raw : Result), xs.length = sig.inputs →
    Entry.Finishes P host (invoke s a (Words.operands xs)) ⟨u, {}, raw.toAdmin⟩ raw →
      Post vm s u sig raw

/-- The caller commits the result slice and headers only on normal return.
Trap and throw leave the provider's final store and the caller's frame intact. -/
inductive Effect (P : Profile) (host : HostSemantics H) (s : Store H) (f : Frame)
    (ma : Nat) (mi : MemInst) (im : Image) (a : Nat) (sig : Words.Signature) :
    Store H → Frame → Result → Prop where
  | values {u : Store H} {ys : List Cell} {next : MemInst}
      (run : Returns P host s im a sig u (.values (Words.operands ys)))
      (hp : Words.Preserves f.module s u) (len : ys.length = sig.outputs)
      (ho : Commit.mem? im sig ys mi = some next) :
      Effect P host s f ma mi im a sig (u.setMem ma next) (Write.applyFrame f ys) (.values [.i32 0])
  | trap {u : Store H} (run : Returns P host s im a sig u .trap)
      (hp : Words.Preserves f.module s u) :
      Effect P host s f ma mi im a sig u f .trap
  | thrown {u : Store H} {addr : Nat} (run : Returns P host s im a sig u (.throw addr))
      (hp : Words.Preserves f.module s u) :
      Effect P host s f ma mi im a sig u f (.throw addr)

end Silmaril.Wasm.Execution.ForthEngine.Builtin.Invoke
