module

public import Silmaril.Wasm.Wax.Full.Compile.PlainReadback.TypeOrder.Defs
import Silmaril.Proofs.Wasm.Wax.Full.Compile.PlainReadback.TypeOrder.Tables

public section

namespace Silmaril.Proofs.Wasm.Wax.Full.Compile.PlainReadback.TypeOrder

open Silmaril.Wasm Silmaril.Wasm.Text.Core
open Silmaril.Wasm.Wax.Full.PlainReadback.TypeOrder Rename

variable {ρ σ : TypeIdx → TypeIdx} (h : Function.LeftInverse σ ρ)
include h

private theorem heap_inv (t : HeapType) : heap σ (heap ρ t) = t := by
  cases t <;> simp [heap, h _]

private theorem ref_inv (t : RefType) : ref σ (ref ρ t) = t := by
  simp [ref, heap_inv h]

private theorem val_inv (t : ValType) : val σ (val ρ t) = t := by
  cases t <;> simp [val, ref_inv h]

private theorem block_inv (t : BlockType) : Rename.block σ (Rename.block ρ t) = t := by
  cases t <;> simp [Rename.block, h _, val_inv h]

private theorem vals (ts : List ValType) : (ts.map (val ρ)).map (val σ) = ts := by
  induction ts <;> simp [*, val_inv h]

private theorem instr_inv (i : Instr) : instr σ (instr ρ i) = i := by
  induction i using Instr.rec (motive_2 := fun xs => (xs.map (instr ρ)).map (instr σ) = xs)
  all_goals first | rfl | simp only [instr, List.map_cons, *, block_inv h, h _, heap_inv h, ref_inv h]
  case select ts => cases ts <;> simp [vals h]

private theorem body_inv (is : Expr) : (is.map (instr ρ)).map (instr σ) = is := by
  induction is <;> simp [*, instr_inv h]

private theorem ext_inv (t : ExternType) : external σ (external ρ t) = t := by
  cases t <;> simp [external, h _, globalType, tableType, val_inv h, ref_inv h]

private theorem data_inv (t : DataMode) : dataMode σ (dataMode ρ t) = t := by
  cases t <;> simp only [dataMode, body_inv h]

private theorem elem_inv (t : ElemMode) : elemMode σ (elemMode ρ t) = t := by
  cases t <;> simp only [elemMode, body_inv h]

omit h in
private theorem map_inv {α : Type} {f g : α → α} (inv : ∀ x, g (f x) = x) (xs : List α) :
    (xs.map f).map g = xs := by
  induction xs <;> simp [*]

private theorem uses_inv (m : Module) (ts : List RecType) :
    uses σ m.types (uses ρ ts m) = m := by
  unfold uses
  simp only [map_inv h]
  congr 1 <;> apply map_inv <;> intro x <;>
    simp only [ext_inv h, globalType, tableType, val_inv h, ref_inv h, h _,
      map_inv (body_inv h), body_inv h, vals h, data_inv h, elem_inv h]

omit h in
theorem roundTrip {a b : List FuncType} (ht : Tables a b) {m : Module}
    (hm : m.types = a.map funcRec) : reorder b a (reorder a b m) = m := by
  unfold reorder
  rw [← hm]
  exact uses_inv (inverse ht) m _

end Silmaril.Proofs.Wasm.Wax.Full.Compile.PlainReadback.TypeOrder
