module

public import Silmaril.Wasm.Wax.Full.Compile.Lower.GetGlobal.Defs
import Silmaril.Proofs.Wasm.Wax.Full.Compile.Lower.GetGlobal

@[expose] public section

/-! # Lowering a read of a name that is not a local: theorems

* `lanes_get`: every registered lane (`Lower.lanesWith L`) declines `get x`, for any `L`, hooks,
  typing and state, and leaves the state unchanged.
* `lowerAt_get_global`: so the production dispatcher lowers `get x`, when `x` is not a local and
  the node has empty hints, to `global.get` of `T.info.remap x.desc`, at any fuel `n + 1`, and
  leaves the lowering state unchanged.

Whether `x` names a global is not checked here: the dispatcher emits `global.get` for every
non-local name the lanes decline. -/

namespace Silmaril.Wasm.Wax.Full.Lower.GetGlobal

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Elab

theorem lanes_get (L : GC.LEnv) (hooks : LowerHooks) (T : Typing) (st : LState) (x : Ident)
    (a : Annot) (h : Hints) :
    ∀ l ∈ lanesWith L, ((l.run hooks (.mk (.get x) a h)).run T).run st = .ok (none, st) :=
  Proofs.Wasm.Wax.Full.Compile.Lower.GetGlobal.lanes_get L hooks T st x a h

theorem lowerAt_get_global (L : GC.LEnv) (T : Typing) (st : LState) (n : Nat) (x : Ident)
    (a : Annot) (h : Hints) (hh : Hints.isEmpty h = true)
    (hl : st.locals.lookup x.desc = none) :
    ((lowerAt (lanesWith L) (n + 1) (.mk (.get x) a h)).run T).run st =
      .ok ([.globalGet (.id (T.info.remap x.desc))], st) :=
  Proofs.Wasm.Wax.Full.Compile.Lower.GetGlobal.lowerAt_get_global L T st n x a h hh hl

end Silmaril.Wasm.Wax.Full.Lower.GetGlobal
