module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.OpTreeTypedInt.Defs

@[expose] public section

namespace Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamOpTreeTypedInt

open Silmaril.Wasm.Wax.Full
open Silmaril.Wasm.Wax.Full.Elab
open Silmaril.Wasm.Wax.Full.Decompile
open Silmaril.Wasm.Wax.Full.Decompile.Param

/-- A production store invariant and shaped tree allocation bounds imply the exact `TypedInt`
consumer predicate used by the lowering induction. The store is the actual post-elaboration store,
and `c` is the first cell allocated for this subtree. -/
theorem typedInt_of_storeInv
    (T : Typing) (t : Silmaril.Wasm.IntType) (base : Nat)
    (e : OpTree) (i : Instr Loc) (c : Nat)
    (hs : e.Shaped i) (hi : StoreInv T.store base ⟨Convert.numType (.int t), none⟩)
    (hbase : base ≤ c) (hsize : c + e.leaves ≤ T.store.nodes.size) :
    e.TypedInt T t i c := by
  induction hs generalizing c with
  | param k x info hints hx =>
    trivial
  | bin o a b op ia ib info hints hop ha hb iha ihb =>
    have hsizeA : c + a.leaves ≤ T.store.nodes.size := by
      simp only [OpTree.leaves] at hsize ⊢
      omega
    have hsizeB : c + a.leaves + b.leaves ≤ T.store.nodes.size := by
      simpa [OpTree.leaves, Nat.add_assoc] using hsize
    refine ⟨?_, ?_, ?_⟩
    · have hc : (a.typedAt ia c).info.cells = #[a.cell c] := by
        cases ha <;> rfl
      simp only [Typing.valType?, Typing.types, hc]
      have hr := OpTree.cell_range a c
      have hfb := find_bounds T.store base ⟨Convert.numType (.int t), none⟩ hi
        (a.cell c) (by omega) (by omega)
      cases t <;> simp [Typing.unpack, hfb.2.2, ival, InferredType.default?, Convert.numType]
    · exact iha c hbase hsizeA
    · exact ihb (c + a.leaves) (by omega) hsizeB

end Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamOpTreeTypedInt
