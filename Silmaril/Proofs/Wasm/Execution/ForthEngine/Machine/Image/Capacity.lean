module

public import Silmaril.Proofs.Wasm.Execution.ForthEngine.Machine.Image.Lanes
public import Silmaril.Wasm.Execution.ForthEngine.Step.Safety

public section
namespace Silmaril.Wasm.Execution.ForthEngine.Machine.Proofs

variable {im : Image} {s : State} {b : Bounds} {env : Env}

theorem live (h : Rep im s) (hf : Fits b s) (pages : Nat) :
    Step.Live im pages ↔ Memory.pagesFor s.size ≤ pages := by
  have ⟨hc, hd, hr⟩ := lengths hf
  rw [pagesFor_le_iff]
  unfold State.size
  constructor
  · rintro ⟨c, d, r⟩
    rw [h.len, indexNat hc] at c
    rw [h.sp, indexNat hd] at d
    rw [h.rp, indexNat hr] at r
    omega
  · intro g
    constructor
    · rw [h.len, indexNat hc]; omega
    · rw [h.sp, indexNat hd]; omega
    · rw [h.rp, indexNat hr]; omega

theorem resize {n m k pages : Nat} (ok : Memory.pagesFor n ≤ pages)
    (size : max n m = max n k) :
    max pages (Memory.pagesFor m) = max pages (Memory.pagesFor k) := by
  unfold Memory.pagesFor at *
  omega

theorem accepted {need : Option Cell} {ws : List (Loc × Cell)} {a : Action}
    (h : Agrees b env im s (.commit need ws) a) (g : granted env need = true) :
    ∃ t, a = .done (t, .ok) ∧ Rep (Step.applyWrites im ws) t ∧
      max s.size t.size = max s.size (demand need) := by
  cases a with
  | external => contradiction
  | done pair =>
    obtain ⟨t, status⟩ := pair
    simp only [Agrees, g, ↓reduceIte] at h
    exact ⟨t, by rw [h.1], h.2⟩

theorem refused {need : Option Cell} {ws : List (Loc × Cell)} {a : Action}
    (h : Agrees b env im s (.commit need ws) a) (g : granted env need = false) :
    a = .done (s, .allocation) := by
  cases a with
  | external => contradiction
  | done pair =>
    obtain ⟨t, status⟩ := pair
    simp only [Agrees, g, Bool.false_eq_true, ↓reduceIte] at h
    rw [h.1, h.2]

end Silmaril.Wasm.Execution.ForthEngine.Machine.Proofs
