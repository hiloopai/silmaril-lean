module

public import Silmaril.Wasm.Execution.ForthEngine.Device.Thms

/-! # A two-page session with a rejected index, overwrite and recovery -/

@[expose] public section
namespace Silmaril.Wasm.Execution.ForthEngine.Device.Tests

open Numerics Core

/-- The first rejected index is still within allocated memory. The second
one would alias zero if scaled in i32 before the bound check. -/
def calls (x y : Cell) : List Call :=
  [.fetch 16384, .store x 16383, .store y 16384, .store 7 16385, .fetch 16385,
   .store 1 0x40000000, .fetch 0, .fetch 16383, .fetch 16384, .store x 16384, .fetch 16384]

def replies (x y : Cell) : List Reply :=
  [some [0], some [], some [], none, none, none, some [0], some [x], some [y], some [], some [x]]

theorem model (x y : Cell) : (session 16385 State.zero (calls x y)).2 = replies x y := rfl

variable {H : Type} {P : Profile} {host : HostSemantics H} {s t : Store H} {rs : List Session.Reply}

/-- The same answers in every Core run from the emitted module. -/
theorem recovered {bs : ByteArray} (h : emit 16385 = .ok bs) (x y : Cell) :
    (∃ m inst, Binary.Core.decode? bs = some m ∧ Entry.ReadyAfter P host ⟨s, m, []⟩ inst ∧
      Session.Run (Session.Call P host inst.instance_) inst.store ((calls x y).map Call.request) t rs) ↔
      t = posts 16385 s.mems.length (initStore 16385 s) (calls x y) ∧ rs = (replies x y).map reply := by
  rw [bytes_session_iff h, model]

example : ∃ bs, emit 16385 = .ok bs := emit_complete (by unfold valid; decide)

example : ∃ bs, emit (2 ^ 30) = .ok bs := emit_complete (Nat.le_refl _)

example : (session 0 State.zero [.store (-1) 0, .fetch 0]).2 = [none, none] := rfl

example : (session 1 State.zero [.store (-1) 0, .fetch (-1), .fetch 0]).2 =
    [some [], none, some [-1]] := rfl

example : ¬ ∃ q : Call, q.word = .store ∧ q.args = [0] := by rw [accepts]; decide

end Silmaril.Wasm.Execution.ForthEngine.Device.Tests
