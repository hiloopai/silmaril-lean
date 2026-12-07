module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.OpTreeElabBinCompose.Defs
import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamOpTreeElabBinCompose

@[expose] public section

namespace Silmaril.Wasm.Wax.Full.Decompile.Param

open Silmaril.Wasm.Wax.Full
open Silmaril.Wasm.Wax.Full.Elab

/-- Combined binary constructor equation with child prefix agreement and range-derived root order. -/
theorem elabAt_binOp_int_compose (cfg : Config) (n : Nat) (op : Located BinOp)
    (a b : Instr Loc) (info : Loc) (hints : Hints) (env : ModuleEnv)
    (s s1 s2 : State) (a' b' : TypedInstr) (ca cb : Cell) (t : IValType)
    (hop : IntCheckOp op.desc) (ht : t.typ = .i32 ∨ t.typ = .i64)
    (ha : ((elabAt cfg n a).run env).run s = .ok (a', s1))
    (hca : a'.info.cells = #[ca])
    (hb : ((elabAt cfg n b).run env).run s1 = .ok (b', s2))
    (hcb : b'.info.cells = #[cb]) (base base' : Nat)
    (hi1 : StoreInv s1.store base t) (hi2 : StoreInv s2.store base' t)
    (hbb : base ≤ base')
    (hagree : ∀ i, i < base' → s2.store.nodes[i]? = s1.store.nodes[i]?)
    (hba : base ≤ ca) (hcross : ca < base') (hbbCell : base' ≤ cb)
    (hcaSize : ca < s2.store.nodes.size) (hcbSize : cb < s2.store.nodes.size)
    (hcaType : s2.store.get ca = .valtype t)
    (hcbType : s2.store.get cb = .valtype t) :
    ∃ s', ((elabAt cfg (n + 1) (.mk (.binOp op a b) info hints)).run env).run s =
        .ok (.mk (.binOp op a' b') (annot #[ca] info) hints, s') ∧
      StoreInv s'.store base t ∧ s'.store.nodes.size = s2.store.nodes.size ∧
      (∀ i, i < base → s'.store.nodes[i]? = s2.store.nodes[i]?) :=
  Proofs.Wasm.Wax.Full.Decompile.ParamOpTreeElabBinCompose.elabAt_binOp_int_compose
      cfg n op a b info hints env s s1 s2 a' b' ca cb t hop ht ha hca hb hcb base base' hi1 hi2 hbb
      hagree hba hcross hbbCell hcaSize hcbSize hcaType hcbType

end Silmaril.Wasm.Wax.Full.Decompile.Param
