module

public import Silmaril.Wasm.Execution.ForthEngine.Memory.Thms
public import Silmaril.Wasm.Execution.ForthEngine.Room.Defs

/-! # A space check can change capacity but cannot change the image -/

public section
namespace Silmaril.Wasm.Execution.ForthEngine.Memory

open Core Room

variable {H : Type} {P : Numerics.Profile} {s : Store H}
  {ma : Nat} {mi next : MemInst} {im : Image} {i : Cell} {out : Option MemInst}

theorem required_eq_pagesFor (i : Cell) : required i = pagesFor (i.toNat + 1) := rfl

theorem Rep.grant (h : Rep mi im) (g : Grant P ma mi i (some next)) : Rep next im := by
  cases g with
  | enough _ => exact h
  | grow _ hg _ => exact (h.grow hg).1

/-- At the current store address, refusal retains the old instance and
success installs the new one. Both represent the same image. -/
theorem Rep.postStore (h : Rep mi im) (hm : s.mems[ma]? = some mi) (g : Grant P ma mi i out) :
    (Room.postStore s ma out).mems[ma]? = some (out.getD mi) ∧ Rep (out.getD mi) im := by
  cases out with
  | none => exact ⟨hm, h⟩
  | some next => exact ⟨by simp [Room.postStore, Store.setMem, (List.getElem?_eq_some_iff.mp hm).1], h.grant g⟩

end Silmaril.Wasm.Execution.ForthEngine.Memory
