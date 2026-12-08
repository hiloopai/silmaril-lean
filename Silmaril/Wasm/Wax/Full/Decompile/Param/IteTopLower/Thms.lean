module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.IteTopLower.Defs
import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamIteTopLower

@[expose] public section

namespace Silmaril.Wasm.Wax.Full.Decompile.Param

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Lower

theorem lowerAt_i32_if (L : GC.LEnv) (T : Typing)
    {c a b : BTree} {ci ai bi : TypedInstr}
    (hc : BTree.LowTyped T .i32 c ci)
    (ha : BTree.LowTyped T .i32 a ai)
    (hb : BTree.LowTyped T .i32 b bi)
    (N : Nat) (hN : max c.depth (max a.depth b.depth) + 3 ≤ N)
    (st : LState)
    (hloc : ∀ k : Fin 2,
      st.locals.lookup (Convert.localName k.val) = some (Convert.localName k.val))
    (hret : st.retLabel = none)
    (lc la lb : Loc) (info : Annot) :
    ((lowerAt (lanesWith L) N
      (.mk (.if_ none ⟨[], [Convert.numType (.int .i32)]⟩
        ci ⟨[ai], la⟩ (some ⟨[bi], lb⟩)) info {}) ).run T).run st =
      .ok (btTcode .i32 c ++
        [.if none (some (.valType (tval .i32))) (btTcode .i32 a) (btTcode .i32 b)], st) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.IteTopLower.lowerAt_i32_if L T hc ha hb N hN st hloc hret lc la lb info

end Silmaril.Wasm.Wax.Full.Decompile.Param
