module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.OpTreeElabTypedEntry.Defs

@[expose] public section

namespace Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamOpTreeElabTypedEntry

open Silmaril.Wasm.Wax.Full
open Silmaril.Wasm.Wax.Full.Decompile
open Silmaril.Wasm.Wax.Full.Decompile.Param
open Silmaril.Wasm.Wax.Full.Elab

/-- Production elaboration entry facts packaged for the lowering consumer. The result includes the
actual `Elab.run` witness, its concrete store size and invariant, and `TypedInt` for the same store
and arbitrary `TypeInfo`. -/
theorem elabFuncWith_shaped_typedInt
    (cfg : Config) (fenv : ModuleEnv) (t : Silmaril.Wasm.IntType)
    {e : OpTree} {i : Instr Loc} (hsh : e.Shaped i) (hd : e.depth ≤ 99999)
    (loc : Loc) (x0 x1 : Ident)
    (hx0 : x0.desc = Convert.localName 0) (hx1 : x1.desc = Convert.localName 1)
    (info : TypeInfo) :
    ∃ st, Elab.run fenv (elabFuncWith cfg
        [(some x0, Convert.numType (.int t)), (some x1, Convert.numType (.int t))]
        [Convert.numType (.int t)] [i] loc none) = .ok ([e.typedAt i 3], st) ∧
      st.nodes.size = 3 + e.leaves ∧
      StoreInv st 3 ⟨Convert.numType (.int t), none⟩ ∧
      e.TypedInt ⟨st, info⟩ t i 3 := by
  obtain ⟨st, hrun, hsize, hinv, _⟩ :=
    elabFuncWith_shaped cfg fenv t hsh hd loc x0 x1 hx0 hx1
  refine ⟨st, hrun, hsize, hinv, ?_⟩
  apply typedInt_of_storeInv ⟨st, info⟩ t 3 e i 3 hsh hinv
  · omega
  · simpa using Nat.le_of_eq hsize.symm

end Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamOpTreeElabTypedEntry
