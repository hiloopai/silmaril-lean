module

public import Silmaril.Wasm.Execution.ForthEngine.Machine.Spec
public import Silmaril.Wasm.Execution.ForthEngine.Step.Defs

/-! # Representation of the list machine by the resident image -/

@[expose] public section
namespace Silmaril.Wasm.Execution.ForthEngine.Machine

abbrev index (n : Nat) : Cell := BitVec.ofNat 32 n

/-- The head occupies the highest live index. Popping needs no erasure. -/
def StackAt (im : Image) (l : Lane) : List Cell → Prop
  | [] => True
  | x :: xs => im (.slot l (index xs.length)) = x ∧ StackAt im l xs

def CodeAt (im : Image) (code : List InstrPair) : Prop :=
  ∀ (i : Nat) (h : i < code.length),
    (im (.slot .op (index i)), im (.slot .imm (index i))) = code[i]

/-- No assumptions about dead cells, including stale program suffixes. -/
structure Rep (im : Image) (s : State) : Prop where
  pc : im (.hdr .pc) = s.pc
  sp : im (.hdr .sp) = index s.data.length
  rp : im (.hdr .rp) = index s.ret.length
  len : im (.hdr .len) = index s.code.length
  code : CodeAt im s.code
  data : StackAt im .data s.data
  ret : StackAt im .ret s.ret

/-- Convert a highest zero-based slot to the required count. -/
def demand : Option Cell → Nat
  | none => 0
  | some i => i.toNat + 1

def granted (env : Env) : Option Cell → Bool
  | none => true
  | some i => env.need (i.toNat + 1)

/-- A local commit determines the new live image and the maximum space
needed across the transition. The external case identifies the exact word
to be checked and invoked by the provider adapter. -/
def Agrees (b : Bounds) (env : Env) (im : Image) (s : State) : Step.Plan → Action → Prop
  | .done status, a => a = .done (s, status)
  | .commit need writes, .done (t, status) =>
    if granted env need then
      status = .ok ∧ Rep (Step.applyWrites im writes) t ∧
        max s.size t.size = max s.size (demand need)
    else status = .allocation ∧ t = s
  | .commit .., .external _ => False
  | .external id, a => a = dispatch b env s .builtin id

/-- Equations of a top-first result writer. The first write is to the
highest slot. This interface lets an adapter use its own implementation. -/
structure WritesDown (write : Cell → Image → List Cell → Image) : Prop where
  nil : ∀ base im, write base im [] = im
  cons : ∀ base im x xs, write base im (x :: xs) =
    write base (im.put (.slot .data (base + index xs.length)) x) xs

end Silmaril.Wasm.Execution.ForthEngine.Machine
