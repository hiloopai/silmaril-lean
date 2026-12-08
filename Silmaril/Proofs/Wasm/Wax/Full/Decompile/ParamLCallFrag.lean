module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.LCallResolve.Defs
public import Silmaril.Wasm.Wax.Full.Compile.Binary.CoreGrammar.Thms

public section

/-! # Proofs: an `LCall` function's resolved body is in the Core grammar fragment -/

namespace Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.LCallFragP

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Decompile.Param
open Silmaril.Wasm.Wax.Full.Binary.CoreGrammar

theorem frag_bcode {t : Silmaril.Wasm.IntType} {n : Nat} :
    ∀ c : LCTree t n, Frag.list c.bcode = true
  | .local _ => rfl
  | .lit _ => rfl
  | .bin _ a b => by simp only [LCTree.bcode, Frag.list_append, frag_bcode a, frag_bcode b]; rfl
  | .call _ a b => by simp only [LCTree.bcode, Frag.list_append, frag_bcode a, frag_bcode b]; rfl

theorem frag_writes {t : Silmaril.Wasm.IntType} {n : Nat} :
    ∀ ws : List (Fin n × LCTree t n),
      Frag.list (ws.flatMap fun w => w.2.bcode ++ [.localSet w.1.val]) = true
  | [] => rfl
  | w :: ws => by
    simp only [List.flatMap_cons, Frag.list_append, frag_bcode w.2, frag_writes ws]; rfl

theorem frag_lcBcode (f : LCFn) : Frag.list (lcBcode f) = true := by
  simp only [lcBcode, Frag.list_append, frag_writes f.ws, frag_bcode f.e]; rfl

end Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.LCallFragP
