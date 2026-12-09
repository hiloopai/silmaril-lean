module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.OpTreeHCode.Defs
import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamOpTreeHCode

@[expose] public section

namespace Silmaril.Wasm.Wax.Full.Decompile.Param

open Silmaril.Wasm.Wax.Full
open Silmaril.Wasm.Wax.Full.Elab
open Silmaril.Wasm.Wax.Full.Lower

/-- Production `lowerAt` on a typed parameter leaf, with the exact reader and lowering state. -/
theorem lowerAt_get_local (lanes : List Lower.LowerLane) (n : Nat) (T : Typing) (st : LState)
    (k : Fin 2) (w : String)
    (hl : st.locals.lookup (Convert.localName k.val) = some w) :
    ((Lower.lowerAt lanes (n + 1)
      (.mk (.get (Convert.ident (Convert.localName k.val))) (annot #[] Loc.dummy) {})).run T).run st =
      .ok ([.localGet (.id w)], st) :=
  Proofs.Wasm.Wax.Full.Decompile.ParamOpTreeHCode.lowerAt_get_local lanes n T st k w hl

theorem lowerAt_get_local_ann (lanes : List Lower.LowerLane) (n : Nat) (T : Typing) (st : LState)
    (x : Ident) (a : Annot) (w : String)
    (hl : st.locals.lookup x.desc = some w) :
    ((Lower.lowerAt lanes (n + 1) (.mk (.get x) a {})).run T).run st =
      .ok ([.localGet (.id w)], st) :=
  Proofs.Wasm.Wax.Full.Decompile.ParamOpTreeHCode.lowerAt_get_local_ann lanes n T st x a w hl

theorem lowerWith_get_local_ann (lanes : List Lower.LowerLane) (T : Typing) (st : LState)
    (x : Ident) (a : Annot) (w : String)
    (hl : st.locals.lookup x.desc = some w) :
    ((Lower.lowerWith lanes (.mk (.get x) a {})).run T).run st =
      .ok ([.localGet (.id w)], st) :=
  Proofs.Wasm.Wax.Full.Decompile.ParamOpTreeHCode.lowerWith_get_local_ann lanes T st x a w hl

end Silmaril.Wasm.Wax.Full.Decompile.Param
