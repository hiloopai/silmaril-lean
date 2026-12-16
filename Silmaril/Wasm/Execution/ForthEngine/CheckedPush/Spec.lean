module

public import Silmaril.Wasm.Execution.ForthEngine.CheckedPush.Defs
public import Silmaril.Wasm.Logic.Words.Defs
public import Silmaril.Wasm.Execution.ForthEngine.Session.Defs

/-! # Independent specification in terms of natural addresses and byte writes -/

@[expose] public section
namespace Silmaril.Wasm.Execution.ForthEngine.CheckedPush

open Core Logic.Words

def depth (B : ByteArray) : Cell := wd B Header.sp.offset

def slot (B : ByteArray) : Nat := (Loc.slot .data (depth B)).address

/-- Successful push writes one cell and advances the depth. -/
def pushed (B : ByteArray) (v : Cell) : ByteArray :=
  wr (wr B (slot B) v) Header.sp.offset (depth B + 1)

/-- Logical refusal precedes the physical capacity check. -/
def result (B : ByteArray) (limit : Cell) : Result :=
  if (depth B).toNat < limit.toNat then
    if slot B + 4 ≤ B.size then .values [.i32 Status.ok.code] else .trap
  else .values [.i32 Status.dataLimit.code]

def after {H : Type} (s : Store H) (ma : Nat) (mt : MemoryType)
    (B : ByteArray) (limit v : Cell) : Store H :=
  if (depth B).toNat < limit.toNat ∧ slot B + 4 ≤ B.size then s.setMem ma ⟨mt, pushed B v⟩ else s

def signature : Validation.DefType :=
  let i : Validation.CValType := .num (.int .i32)
  Validation.Ty.defn (.group (.cons (.sub true .nil
    (.func (.cons i (.cons i .nil)) (.cons i .nil))) .nil)) 0

def interface : Validation.CModuleType := ⟨[], [.func signature, .mem memory]⟩

def modInst : ModuleInst where
  types := [signature]
  funcs := [0]
  mems := [0]
  exports := [⟨"push", .func 0⟩, ⟨"memory", .mem 0⟩]

def resident {H : Type} (B : ByteArray) : Store H where
  funcs := [⟨signature, modInst, .wasm push⟩]
  mems := [⟨memory, B⟩]

def initial : ByteArray := ⟨Array.replicate 65536 0⟩

/-- Vary the logical limit and pushed value independently on each call. -/
abbrev Query := {limit : Cell // limit ≤ maxSlots} × Cell

def request (q : Query) : Session.Request := ⟨"push", [.i32 q.1, .i32 q.2]⟩

def update (B : ByteArray) (q : Query) : ByteArray :=
  if (depth B).toNat < q.1.val.toNat ∧ slot B + 4 ≤ B.size then pushed B q.2 else B

def transition : Session.Transition ByteArray Query Session.Reply :=
  fun B q bs reply => bs = update B q ∧ reply = .done (result B q.1)

def represents {H : Type} (B : ByteArray) (s : Store H) : Prop :=
  8 ≤ B.size ∧ s = resident B

end Silmaril.Wasm.Execution.ForthEngine.CheckedPush
