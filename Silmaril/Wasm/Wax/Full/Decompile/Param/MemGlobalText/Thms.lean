module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.MemGlobalText.Defs
import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamMemGlobalText

public section

namespace Silmaril.Wasm.Wax.Full.Decompile.Param.MemPrefix

open FieldSeqParse FieldRoundTrip

/-- Prepending plain memories preserves the source contract of any certified suffix.
The starting index affects names only. No limits or vector-size check is involved. -/
theorem renderParse (ms : List Wasm.MemoryType) (k : Nat) (tail : List (FieldSeg × String))
    (ht : ∀ t ∈ tail, FieldRT t.1 t.2) :
    let m := fields ms k ++ tail.map (fun t => t.1.target)
    ∃ s p, Render.render m = .ok s ∧ parseString s = .ok p ∧ relocModule Loc.dummy p = m :=
  Proofs.Wasm.Wax.Full.Decompile.Param.MemGlobalText.renderParse ms k tail ht

/-- Recover the located prefix without erasing the suffix's parser spans before lowering. -/
theorem splitLocated (ms : List Wasm.MemoryType) (k : Nat) (tail p : Module Loc)
    (h : relocModule Loc.dummy p = fields ms k ++ tail) :
    ∃ sites : List Site, ∃ q, sites.map Site.key = ms.zipIdx k ∧
      p = sites.map Site.field ++ q ∧ relocModule Loc.dummy q = tail :=
  Proofs.Wasm.Wax.Full.Decompile.Param.MemGlobalText.splitLocated ms k tail p h

end Silmaril.Wasm.Wax.Full.Decompile.Param.MemPrefix

namespace Silmaril.Wasm.Wax.Full.Decompile.Param.MemGlobal

variable (rs : List Row) (b : BitVec 32) (n : String)

/-- The signed literal and escaped export name need no hypotheses: even the empty name,
non-ASCII bytes and the minimum signed value are covered. Only locations change. -/
theorem text : ∃ s p, Render.render (ast rs b n) = .ok s ∧
    parseString s = .ok p ∧ relocModule Loc.dummy p = ast rs b n :=
  Proofs.Wasm.Wax.Full.Decompile.Param.MemGlobalText.text rs b n

/-- Memory validity is needed by decompile's validation, not by the renderer or parser.
This stops at the actual located AST and makes no lowering or binary encoding claim. -/
theorem sourcePrefix (hv : ∀ r ∈ rs, r.2.Valid) :
    ∃ p, RoundTrip.sourcePrefix (core rs b n) = .ok p ∧ relocModule Loc.dummy p = ast rs b n :=
  Proofs.Wasm.Wax.Full.Decompile.Param.MemGlobalText.sourcePrefix rs b n hv

end Silmaril.Wasm.Wax.Full.Decompile.Param.MemGlobal
