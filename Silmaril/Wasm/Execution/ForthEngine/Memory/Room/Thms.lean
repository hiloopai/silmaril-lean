module

public import Silmaril.Wasm.Execution.ForthEngine.Memory.Room.Defs
public import Silmaril.Wasm.Execution.ForthEngine.Memory.Room.Image
public import Silmaril.Wasm.Execution.ForthEngine.Memory.Instructions.Thms
public import Silmaril.Wasm.Execution.ForthEngine.Room.Thms
import Silmaril.Proofs.Wasm.Execution.ForthEngine.Memory.Room

/-! # Exact outcomes of the emitted Forth space check -/

public section
namespace Silmaril.Wasm.Execution.ForthEngine.Memory

open Core Numerics Room Register

variable {H : Type} {P : Profile} {host : HostSemantics H} {s : Store H} {f : Frame}
  {ma : Nat} {mi : MemInst} {i : Cell} {need : Expr} {vs : List Val} {rest : List Admin}
  {z : Config H}

/-- Use an operand proof without coupling the space check to an operand language. -/
theorem NeedInv.of_forced (h : ∀ (vs : List Val) (rest : List Admin),
    Forced P host ⟨s, f, vals vs ++ expression need ++ rest⟩
      ⟨s, f, vals (vs ++ [.i32 i]) ++ rest⟩) : NeedInv P host s f need i :=
  fun vs rest _ hz hs => ((h vs rest).reaches hz).mp hs

/-- Cancel the check up to any irreducible endpoint, including an abrupt
exit of the continuation. The continuation receives the actual post-store. -/
theorem emit_inv (hn : NeedInv P host s f need i) (hm : s.mem? f ⟨0⟩ = some (ma, mi))
    (hi : i < maxSlots) (ha : mi.type.address = .i32) (hb : mi.pages ≤ 65536)
    (hz : ∀ d, ¬ Step P host z d)
    (hs : Steps P host ⟨s, f, vals vs ++ expression (emit need) ++ rest⟩ z) :
    ∃ out, Grant P ma mi i out ∧
      Steps P host ⟨postStore s ma out, f, vals (vs ++ [.i32 (flag out)]) ++ rest⟩ z :=
  Proofs.cancel hn hm hi ha hb hz hs

/-- With a forward evaluation of the index, every permitted grant or
refusal followed by the continuation is also a real execution. -/
theorem emit_seq_iff (hn : NeedInv P host s f need i) (he : EvalExpr P host s f need s f [.i32 i])
    (hm : s.mem? f ⟨0⟩ = some (ma, mi)) (hi : i < maxSlots)
    (ha : mi.type.address = .i32) (hb : mi.pages ≤ 65536) (hz : ∀ d, ¬ Step P host z d) :
    Steps P host ⟨s, f, vals vs ++ expression (emit need) ++ rest⟩ z ↔
      ∃ out, Grant P ma mi i out ∧
        Steps P host ⟨postStore s ma out, f, vals (vs ++ [.i32 (flag out)]) ++ rest⟩ z := by
  refine ⟨emit_inv hn hm hi ha hb hz, fun ⟨out, g, tail⟩ => ?_⟩
  rw [vals_append] at tail
  exact (Steps.ctxtInstrs (emit_eval he hm hi ha hb g)).trans tail

/-- In isolation all irreducible outcomes contain one flag, with locals unchanged. -/
theorem emit_iff (hn : NeedInv P host s f need i) (he : EvalExpr P host s f need s f [.i32 i])
    (hm : s.mem? f ⟨0⟩ = some (ma, mi)) (hi : i < maxSlots)
    (ha : mi.type.address = .i32) (hb : mi.pages ≤ 65536) (hz : ∀ d, ¬ Step P host z d) :
    Steps P host ⟨s, f, expression (emit need)⟩ z ↔
      ∃ out, Grant P ma mi i out ∧ z = ⟨postStore s ma out, f, [constI32 (flag out)]⟩ :=
  Proofs.isolated hn he hm hi ha hb hz

end Silmaril.Wasm.Execution.ForthEngine.Memory
