module

public import Silmaril.Wasm.Execution.ForspEngine.Defs
public import Silmaril.Wasm.Execution.ForthEngine.Thms

public section
namespace Silmaril.Wasm.Execution.ForspEngine.Proofs

theorem limit_eq {b : Bounds} (hb : b.valid) :
    b.limit.toNat = 32 + 2 * b.nodes.toNat := by
  have hn := hb.1
  change b.nodes.toNat ≤ 134217711 at hn
  simp only [Bounds.limit, BitVec.toNat_add, BitVec.toNat_mul,
    show base.toNat = 32 from rfl, show (2 : Cell).toNat = 2 from rfl]
  omega

theorem node_fits {b : Bounds} {im : Image} {pages : Nat} {h : Handle}
    (hl : Live b im pages) (inHeap : h < im (.hdr .len)) (even : h.toNat % 2 = 0)
    (f : Field) : (f.loc h).fits pages := by
  have size := hl.heap
  have endEven := hl.even
  change h.toNat < (im (.hdr .len)).toNat at inHeap
  cases f <;> simp only [Field.loc, ForthEngine.Loc.slot_fits_iff,
    BitVec.toNat_add, show (1 : Cell).toNat = 1 from rfl] <;> omega

theorem live_zero (b : Bounds) {pages : Nat} (hp : 0 < pages) :
    Live b ForthEngine.Image.zero pages := by
  constructor <;> simp only [ForthEngine.Image.zero, BitVec.le_def,
    show (0 : Cell).toNat = 0 from rfl] <;> omega

end Silmaril.Wasm.Execution.ForspEngine.Proofs
