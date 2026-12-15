module

public import Silmaril.Wasm.Execution.ForthEngine.Builtin.Effect
public import Silmaril.Wasm.Execution.ForthEngine.Machine.Spec

/-! # Imported words in the list machine

The list machine chooses an action. The admissible allocation decisions
come from Core. The world carries the actual store and caller frame.
-/

@[expose] public section
namespace Silmaril.Wasm.Execution.ForthEngine.Builtin.Source

open Core Numerics
variable {H : Type}

/-- Inspect the logical checks before asking Core for space. Only a valid
word with a net increase in depth requests a slot. -/
def requested (b : Bounds) (ws : Words.Table) (ready : Bool) (q : Machine.State) (id : Cell) :
    Option Cell :=
  match Machine.preflight b { arity := arity ws ready } q id with
  | .error _ => none
  | .ok req => need q.data.length ⟨req.args.length, req.outputs⟩

/-- The one allocation decision for this instruction. -/
def env (ws : Words.Table) (ready : Bool) (mi : MemInst) (out : Option MemInst) : Machine.Env :=
  { arity := arity ws ready, need := Machine.space mi.pages (fun _ => out.isSome) }

/-- Write returned cells and both headers from list lengths and the logical
PC. No read of the resident image determines the result of the list machine. -/
def written (q : Machine.State) (args ys : List Cell) (mi : MemInst) : Option MemInst := do
  let depth := q.data.length - args.length
  let m ← Write.applyMem? (BitVec.ofNat 32 depth) mi ys
  Step.writeMem m [(.hdr .sp, BitVec.ofNat 32 (depth + ys.length)), (.hdr .pc, q.pc + 1)]

def result : Machine.Signal Nat → Result
  | .status st => .values [.i32 st.code]
  | .trap => .trap
  | .thrown a => .throw a

/-- Finite provider invocation from the reserved store. Arguments are in
Wasm order. Preservation applies even to traps and throws. -/
def returns (P : Profile) (host : HostSemantics H) (s : Store H) (f : Frame)
    (id : Cell) (args : List Cell) (u : Store H) (r : Result) : Prop :=
  ∃ a, f.module.funcs[id.toNat]? = some a ∧
    Entry.Finishes P host (invoke s a (args.map Val.i32)) ⟨u, {}, r.toAdmin⟩ r ∧
    Words.Preserves f.module s u

/-- The world returned to the caller includes prior growth and every
provider effect. Only a normal return changes the stack and headers. -/
inductive Provider (P : Profile) (host : HostSemantics H) (ma : Nat) (mi : MemInst)
    (q : Machine.State) : Machine.Provider (Store H × Frame) Nat where
  | values {s u f id args ys next}
      (h : returns P host (s.setMem ma mi) f id args u (.values (Words.operands ys)))
      (hw : written q args ys mi = some next) :
      Provider P host ma mi q (s, f) id args (u.setMem ma next, Write.applyFrame f ys) (.values ys.reverse)
  | trap {s u f id args}
      (h : returns P host (s.setMem ma mi) f id args u .trap) :
      Provider P host ma mi q (s, f) id args (u, f) .trap
  | thrown {s u f id args a}
      (h : returns P host (s.setMem ma mi) f id args u (.throw a)) :
      Provider P host ma mi q (s, f) id args (u, f) (.thrown a)

/-- Open builtin execution, with the same status, trap and exception
observations as the enclosing interpreter. -/
def Executes (P : Profile) (host : HostSemantics H) (s : Store H) (f : Frame)
    (ma : Nat) (mi : MemInst) (b : Bounds) (ws : Words.Table) (ready : Bool)
    (q : Machine.State) (id : Cell) (t : Store H) (g : Frame) (q' : Machine.State)
    (pages : Nat) (r : Result) : Prop :=
  ∃ out sig, Step.Reserve P ma mi (requested b ws ready q id) out ∧
    Machine.Handles (Provider P host ma (out.getD mi) q) ⟨q, mi.pages, (s, f)⟩
      (Machine.dispatch b (env ws ready mi out) q .builtin id) ⟨q', pages, (t, g)⟩ sig ∧
    result sig = r

end Silmaril.Wasm.Execution.ForthEngine.Builtin.Source
