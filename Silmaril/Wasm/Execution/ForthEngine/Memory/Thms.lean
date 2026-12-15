module

public import Silmaril.Wasm.Execution.ForthEngine.Memory.Layout
public import Silmaril.Wasm.Logic.Memory.Thms
import Silmaril.Proofs.Wasm.Execution.ForthEngine.Memory.Cells
import Silmaril.Proofs.Wasm.Execution.ForthEngine.Memory.Growth

/-! # Refinement of the cell image by Core byte memory -/

public section
namespace Silmaril.Wasm.Execution.ForthEngine.Memory

variable {mi out : Core.MemInst} {im : Image} {loc q : Loc} {v : Cell} {b : ByteArray}

/-- Distinct locations never overlap, even if the observing load is out of bounds. -/
theorem load_other (hw : Execution.Memory.store mi.bytes loc.address (count := 4) v = some b)
    (hne : loc ≠ q) : Execution.Memory.load b q.address 4 = Execution.Memory.load mi.bytes q.address 4 :=
  Logic.Core.load_store_disjoint hw (Loc.disjoint hne)

namespace Rep

theorem initial {mt : MemoryType} (h32 : mt.address = .i32) {k : Nat} (hk : 1 ≤ k) (hm : k ≤ 65536) :
    Rep ⟨mt, ByteArray.mk (Array.replicate (k * 65536) 0)⟩ Image.zero :=
  Proofs.initial mt h32 k hk hm

theorem inBounds (h : Rep mi im) (hf : loc.fits mi.pages) : loc.address + 4 ≤ mi.bytes.size :=
  h.size.symm ▸ hf

theorem load_oob (h : Rep mi im) (hf : ¬ loc.fits mi.pages) :
    Execution.Memory.load mi.bytes loc.address 4 = none :=
  Logic.Core.load_eq_none (h.size.symm ▸ Nat.lt_of_not_ge hf)

theorem store_oob (h : Rep mi im) (hf : ¬ loc.fits mi.pages) (v : Cell) :
    Execution.Memory.store mi.bytes loc.address (count := 4) v = none := by
  have hn : ¬ loc.address + 4 ≤ mi.bytes.size := h.size.symm ▸ hf
  simp only [Execution.Memory.store, Execution.Memory.writeBytes, Execution.Memory.encodeLE_size, hn, ↓reduceIte]

/-- Any successful concrete store implements exactly one abstract update. -/
theorem stored (h : Rep mi im)
    (hw : Execution.Memory.store mi.bytes loc.address (count := 4) v = some b) :
    Rep { mi with bytes := b } (im.put loc v) := Proofs.stored h hw

theorem store (h : Rep mi im) (hf : loc.fits mi.pages) (v : Cell) :
    ∃ b, Execution.Memory.store mi.bytes loc.address (count := 4) v = some b ∧
      Rep { mi with bytes := b } (im.put loc v) ∧ b.size = mi.bytes.size :=
  let hw := Logic.Core.store_eq (n := 4) v (h.inBounds hf)
  ⟨_, hw, h.stored hw, Logic.Core.size_store hw⟩

/-- Successful allocation preserves the entire image, including newly
allocated locations that could not previously be loaded. -/
theorem grow (h : Rep mi im) {delta : Nat} (hg : mi.grow? delta = some out) :
    Rep out im ∧ out.pages = mi.pages + delta :=
  Proofs.grow h hg

/-- The deterministic bounds check. The Core growth instruction
additionally consults the allocation policy and may refuse. -/
theorem grow_none_iff (h : Rep mi im) (delta : Nat) :
    mi.grow? delta = none ↔ ¬ CanGrow mi delta := by
  simp [Core.MemInst.grow?, h.mem32, show 2 ^ (AddrType.i32.width - 16) = 65536 from rfl, CanGrow, Core.MemInst.pages]

end Rep
end Silmaril.Wasm.Execution.ForthEngine.Memory
