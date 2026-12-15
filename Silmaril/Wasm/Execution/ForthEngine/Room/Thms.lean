module

public import Silmaril.Wasm.Execution.ForthEngine.Room.Defs
public import Silmaril.Wasm.Execution.ForthEngine.Thms
public import Silmaril.Wasm.Execution.Core.Step
import Silmaril.Proofs.Wasm.Execution.ForthEngine.Room.Evaluation

/-! # Minimal growth, refusal and Core evaluation of the space check -/

public section
namespace Silmaril.Wasm.Execution.ForthEngine.Room

open Core Numerics

variable {P : Profile} {ma : Nat} {mi mi' : MemInst} {i : Cell}
  {o : GrowKind → Nat → Nat → Nat → Bool} {out : Option MemInst}

/-- The page count is minimal for every lane. -/
theorem slot_fits_iff (l : Lane) (i : Cell) (pages : Nat) :
    (Loc.slot l i).fits pages ↔ required i ≤ pages := by
  rw [Loc.slot_fits_iff]
  unfold required
  omega

theorem slot_fits (l : Lane) (i : Cell) : (Loc.slot l i).fits (required i) :=
  (slot_fits_iff l i _).mpr (Nat.le_refl _)

theorem required_le (hi : i < maxSlots) : required i ≤ 65536 := Proofs.required_le hi

theorem grant_total (P : Profile) (ma : Nat) (mi : MemInst) (i : Cell) :
    ∃ out, Grant P ma mi i out :=
  Proofs.grant_total P ma mi i

theorem Grant.pages (g : Grant P ma mi i (some mi')) :
    mi'.pages = max mi.pages (required i) := Proofs.grant_pages g

theorem Grant.slot_fits (g : Grant P ma mi i (some mi')) (l : Lane) :
    (Loc.slot l i).fits mi'.pages := by
  rw [slot_fits_iff, g.pages]
  exact Nat.le_max_right _ _

/-- With the nondeterministic grow policy, refusal can coexist with success. -/
theorem Grant.none_iff (ha : mi.type.address = .i32) (hi : i < maxSlots) :
    Grant P ma mi i none ↔ mi.pages < required i ∧
      (P.growMayFail .memory ma mi.pages (required i - mi.pages) ∨
        ∃ m, mi.type.limits.max = some m ∧ m.val < required i) :=
  Proofs.grant_none_iff ha hi

theorem Grant.unique {a b : Option MemInst}
    (g : Grant (.deterministic o) ma mi i a) (h : Grant (.deterministic o) ma mi i b) :
    a = b := Proofs.grant_unique g h

/-- The deterministic engine refuses precisely when more pages are needed
and the oracle or the declared maximum prevents that allocation. -/
theorem Grant.refused_iff (g : Grant (.deterministic o) ma mi i out)
    (ha : mi.type.address = .i32) (hi : i < maxSlots) :
    out = none ↔ mi.pages < required i ∧
      (o .memory ma mi.pages (required i - mi.pages) = true ∨
        ∃ m, mi.type.limits.max = some m ∧ m.val < required i) := by
  have h : out = none ↔ Grant (.deterministic o) ma mi i none := ⟨fun e => e ▸ g, g.unique⟩
  exact h.trans (Grant.none_iff ha hi)

variable {H : Type} {host : HostSemantics H} {s : Store H} {f : Frame} {need : Expr}

theorem required_eval (hn : EvalExpr P host s f need s f [.i32 i]) (hi : i < maxSlots) :
    EvalExpr P host s f (requiredCode need) s f [.i32 (BitVec.ofNat 32 (required i))] :=
  Proofs.required_eval hn hi

/-- Each permitted outcome has a Core reduction. The index computation
may be replayed from the same store and frame on the growth path. -/
theorem emit_eval (hn : EvalExpr P host s f need s f [.i32 i])
    (hm : s.mem? f ⟨0⟩ = some (ma, mi)) (hi : i < maxSlots)
    (ha : mi.type.address = .i32) (hb : mi.pages ≤ 65536) (g : Grant P ma mi i out) :
    EvalExpr P host s f (emit need) (postStore s ma out) f [.i32 (flag out)] :=
  Proofs.emit_eval hn hm hi ha hb g

example : required 4094 = 1 ∧ required 4095 = 2 := by decide

example (h : mi.pages = 1) : Grant (.deterministic (fun _ _ _ _ => true)) ma mi 4095 none :=
  .fail (by rw [h]; decide) (.inl rfl)

end Silmaril.Wasm.Execution.ForthEngine.Room
