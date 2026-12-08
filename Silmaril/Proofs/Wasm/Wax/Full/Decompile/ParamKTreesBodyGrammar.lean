module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.KTreesBody.Defs
public import Silmaril.Wasm.Wax.Full.Compile.Binary.CoreGrammar.Thms

public section

/-! # Proofs: a `KTree`'s resolved body is in the Core grammar fragment -/

namespace Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.KTreesBodyGrammarP

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Decompile.Param
open Silmaril.Wasm.Wax.Full.Binary.CoreGrammar

theorem frag_bcode {t : Silmaril.Wasm.IntType} : ∀ c : KTree t, Frag.list c.bcode = true
  | .param _ => rfl
  | .lit _ => rfl
  | .bin _ a b => by simp only [KTree.bcode, Frag.list_append, frag_bcode a, frag_bcode b]; rfl
  | .call _ a b => by simp only [KTree.bcode, Frag.list_append, frag_bcode a, frag_bcode b]; rfl

end Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.KTreesBodyGrammarP
