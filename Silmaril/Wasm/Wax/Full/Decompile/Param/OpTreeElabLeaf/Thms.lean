module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.OpTreeElabLeaf.Defs
import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamOpTreeElabLeaf

@[expose] public section

namespace Silmaril.Wasm.Wax.Full.Decompile.Param

open Silmaril.Wasm.Wax.Full
open Silmaril.Wasm.Wax.Full.Elab

/-- Production elaboration of a relocated parameter leaf at its `typedAt` representation. -/
theorem elabAt_typedAt_param (cfg : Config) (n c : Nat) (k : Fin 2)
    (x : Ident) (info : Loc) (hints : Hints) (env : ModuleEnv) (s : State)
    (l : LocalInfo) (t : IValType)
    (hx : x.desc = Convert.localName k.val) (hh : hints = {})
    (hc : c = s.store.nodes.size)
    (hl : s.locals.lookup x.desc = some l)
    (ht : s.store.get l.cell = .valtype t) (hu : l.cell ∉ s.uninit) :
    ((elabAt cfg (n + 1) (.mk (.get x) info hints)).run env).run s =
      .ok ((OpTree.param k).typedAt (.mk (.get x) info hints) c,
        { s with store := (s.store.make (.valtype t)).2 }) :=
  Proofs.Wasm.Wax.Full.Decompile.ParamOpTreeElabLeaf.elabAt_typedAt_param
    cfg n c k x info hints env s l t hx hh hc hl ht hu

end Silmaril.Wasm.Wax.Full.Decompile.Param
