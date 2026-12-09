module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.OpTreeElabTypedEntry.Defs
import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamOpTreeElabTypedEntry

@[expose] public section

namespace Silmaril.Wasm.Wax.Full.Decompile.Param

open Silmaril.Wasm.Wax.Full
open Silmaril.Wasm.Wax.Full.Elab

/-- Production elaboration witness and `TypedInt` store bridge for a shaped tree body. -/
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
      e.TypedInt ⟨st, info⟩ t i 3 :=
  Proofs.Wasm.Wax.Full.Decompile.ParamOpTreeElabTypedEntry.elabFuncWith_shaped_typedInt
    cfg fenv t hsh hd loc x0 x1 hx0 hx1 info

end Silmaril.Wasm.Wax.Full.Decompile.Param
