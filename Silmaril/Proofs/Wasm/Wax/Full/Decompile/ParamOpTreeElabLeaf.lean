module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.OpTreeElabLeaf.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.Param.OpTreeElab.Thms

@[expose] public section

namespace Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamOpTreeElabLeaf

open Silmaril.Wasm.Wax.Full
open Silmaril.Wasm.Wax.Full.Decompile
open Silmaril.Wasm.Wax.Full.Decompile.Param
open Silmaril.Wasm.Wax.Full.Elab

/-- Production elaboration of a relocated parameter leaf, identified with its `typedAt` result.
The source annotation and hints are retained, and one fresh store cell is added. The consumer
supplies empty hints when it needs the lowering leaf equation. -/
theorem elabAt_typedAt_param (cfg : Config) (n c : Nat) (k : Fin 2)
    (x : Ident) (info : Loc) (hints : Hints) (env : ModuleEnv) (s : State)
    (l : LocalInfo) (t : IValType)
    (hc : c = s.store.nodes.size)
    (hl : s.locals.lookup x.desc = some l)
    (ht : s.store.get l.cell = .valtype t)
    (hu : l.cell ∉ s.uninit) :
    ((elabAt cfg (n + 1) (.mk (.get x) info hints)).run env).run s =
      .ok ((OpTree.param k).typedAt (.mk (.get x) info hints) c,
        { s with store := (s.store.make (.valtype t)).2 }) := by
  simpa [OpTree.typedAt, hc] using
    (Param.elabAt_get_local cfg n x info hints env s l t hl ht hu)

end Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamOpTreeElabLeaf
