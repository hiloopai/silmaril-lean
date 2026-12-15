module

public import Silmaril.Wasm.Execution.ForthEngine.Memory.Layout
public import Silmaril.Wasm.Logic.Memory.Thms

/-! # Representation after a four-byte write -/

namespace Silmaril.Wasm.Execution.ForthEngine.Memory.Proofs

variable {mi : Core.MemInst} {im : Image} {l : Loc} {v : Cell} {b : ByteArray}

public theorem stored (h : Rep mi im)
    (hw : Execution.Memory.store mi.bytes l.address (count := 4) v = some b) :
    Rep { mi with bytes := b } (im.put l v) := by
  have sz := Logic.Core.size_store hw
  have same : ({ mi with bytes := b } : Core.MemInst).pages = mi.pages := by
    simp only [Core.MemInst.pages, sz]
  have fit : l.fits mi.pages := by
    have hb := ((Execution.Memory.writeBytes_eq_some_iff _ _ _ _).mp hw).1
    simpa only [Execution.Memory.encodeLE_size, h.size, Loc.fits] using hb
  refine ⟨h.mem32, ?_, ?_, ?_, ?_, ?_⟩
  · rw [same]; exact sz.trans h.size
  · rw [same]; exact h.positive
  · rw [same]; exact h.limit
  · intro q hq
    rw [same] at hq
    by_cases e : q = l
    · subst q; simpa [Image.put] using Logic.Core.load_store_same hw
    · simp only [Image.put, e, ↓reduceIte]
      exact (Logic.Core.load_store_disjoint hw (Loc.disjoint (Ne.symm e))).trans (h.load hq)
  · intro q hq
    rw [same] at hq
    have ne : q ≠ l := fun e => hq (e.symm ▸ fit)
    simpa [Image.put, ne] using h.zero hq

end Silmaril.Wasm.Execution.ForthEngine.Memory.Proofs
