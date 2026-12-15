module

public import Silmaril.Wasm.Execution.ForthEngine.Machine.Image.Defs
public import Silmaril.Wasm.Execution.ForthEngine.Machine.Thms
public import Silmaril.Wasm.Execution.ForthEngine.Step.Safety
import Silmaril.Proofs.Wasm.Execution.ForthEngine.Machine.Image.Fetch
import Silmaril.Proofs.Wasm.Execution.ForthEngine.Machine.Image.Capacity

/-! # Agreement with the resident engine's command plans -/

public section
namespace Silmaril.Wasm.Execution.ForthEngine.Machine

variable {im : Image} {s : State} {b : Bounds} {env : Env}

theorem Rep.initial : Rep Image.zero reset := by
  simp [Proofs.repIff, Image.zero, reset, StackAt, CodeAt, index]

theorem reset_fits : Fits b reset := by simp [Fits, reset]

theorem append_fits (hf : Fits b s) (w : InstrPair) : Fits b (append b env s w).1 := by
  unfold append Fits at *; grind

theorem push_fits (hf : Fits b s) (x : Cell) : Fits b (push b env s x).1 := by
  unfold push Fits at *; grind

theorem enter_fits (hf : Fits b s) (pc : Cell) : Fits b (enter s pc).1 := by
  unfold enter Fits at *; grind

theorem Rep.spNat (h : Rep im s) (hf : Fits b s) : (im (.hdr .sp)).toNat = s.data.length := by
  rw [h.sp, Proofs.indexNat (Proofs.lengths hf).2.1]

theorem Rep.rpNat (h : Rep im s) (hf : Fits b s) : (im (.hdr .rp)).toNat = s.ret.length := by
  rw [h.rp, Proofs.indexNat (Proofs.lengths hf).2.2]

theorem Rep.lenNat (h : Rep im s) (hf : Fits b s) : (im (.hdr .len)).toNat = s.code.length := by
  rw [h.len, Proofs.indexNat (Proofs.lengths hf).1]

theorem Rep.live_iff (h : Rep im s) (hf : Fits b s) (pages : Nat) :
    Step.Live im pages ↔ Memory.pagesFor s.size ≤ pages :=
  Proofs.live h hf pages

theorem StackAt.read {l : Lane} {xs : List Cell} {i : Nat}
    (h : StackAt im l xs) (hi : i < xs.length) :
    im (.slot l (index (xs.length - 1 - i))) = xs[i] :=
  Proofs.stackRead h hi

/-- Local instruction execution, all faults and the exact external word index. -/
theorem stepPlan_agrees (h : Rep im s) (hf : Fits b s) :
    Agrees b env im s (Step.stepPlan b im) (openStep b env s) :=
  Proofs.fetch h hf

theorem reset_agrees :
    Agrees b env im s (Step.resetCmd.plan im []) (.done (reset, .ok)) :=
  Proofs.resetPlan

theorem append_agrees (h : Rep im s) (hf : Fits b s) (w : InstrPair) :
    Agrees b env im s ((Step.appendCmd b).plan im [w.1, w.2]) (.done (append b env s w)) :=
  Proofs.appendPlan h hf w

theorem push_agrees (h : Rep im s) (hf : Fits b s) (x : Cell) :
    Agrees b env im s ((Step.pushCmd b).plan im [x]) (.done (push b env s x)) :=
  Proofs.pushPlan h hf x

theorem enter_agrees (h : Rep im s) (hf : Fits b s) (pc : Cell) :
    Agrees b env im s (Step.enterCmd.plan im [pc]) (.done (enter s pc)) :=
  Proofs.enterPlan h hf pc

theorem peek_agrees (h : Rep im s) (hf : Fits b s) (i : Cell) :
    (if i.toNat < (im (.hdr .sp)).toNat then (Step.peekCell.eval im [i]).zeroExtend 64
      else -1) = peek s i :=
  Proofs.peekPlan h hf i

variable {need : Option Cell} {ws : List (Loc × Cell)} {a : Action}

theorem Agrees.accepted (h : Agrees b env im s (.commit need ws) a)
    (g : granted env need = true) :
    ∃ t, a = .done (t, .ok) ∧ Rep (Step.applyWrites im ws) t ∧
      max s.size t.size = max s.size (demand need) :=
  Proofs.accepted h g

theorem Agrees.refused (h : Agrees b env im s (.commit need ws) a)
    (g : granted env need = false) : a = .done (s, .allocation) :=
  Proofs.refused h g

/-- The size equation in `Agrees.accepted` determines the exact page count. -/
theorem pagesAfter_commit {pages : Nat} {t : State}
    (ok : Memory.pagesFor s.size ≤ pages) (size : max s.size t.size = max s.size (demand need)) :
    (Action.done (t, .ok)).pagesAfter pages = max pages (Memory.pagesFor (demand need)) :=
  Proofs.resize ok size

end Silmaril.Wasm.Execution.ForthEngine.Machine
