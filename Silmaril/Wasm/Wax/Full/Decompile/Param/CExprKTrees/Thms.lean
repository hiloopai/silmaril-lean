module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.CExprKTrees.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.Param.SourceModule.Thms
public import Silmaril.Wasm.Wax.Full.Decompile.Param.KTreesLowerBridge.Thms
public import Silmaril.Wasm.Wax.Full.Decompile.Param.KTreesPipeline.Thms
public import Silmaril.Wasm.Wax.Full.Decompile.Param.KTreesValid.Thms
public import Silmaril.Wasm.Wax.Full.Decompile.Param.SourceKTrees.Thms
import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamCExprKTrees

/-! # The `KTree` profile through the `CExpr` source round trip, then lowering, resolution and
validation

**The bridge.** Every `KTree` is a `CExpr` (`toC`, with `wax_toC : (toC k).wax = k.wax`).
Every function of the profile is a `SourceModule` field: its body is the single statement
`eStmt (toC k)`, and its name `f_i` and type `t_k` satisfy the lexer side conditions for every
`i` (`identOk_funcName`, proved, not assumed). The two type fields are `FuncTypeRoundTrip`
declarations. All fields satisfy `SourceModule`'s premise (`supported_ktreesRts`), and their
targets are exactly `ktreesAst fs` (`targets_ktreesRts`).

**Source round trip, no premises** (`parseString_render_ktreesAst_c`,
`parseBytes_render_ktreesAst_c`). Production `Render.render (ktreesAst fs)` succeeds, and
production `parseString` (resp. `parseBytes` of its UTF-8) returns a module `p` with
`relocModule Loc.dummy p = ktreesAst fs`. This goes through the `CExpr` statement family
(`SourceModule.parseString_render_module`), independently of `KTreesParse`. It is a source round
trip up to locations, not name resolution.

**Composition with landed elaboration** (`parseBytes_lower_resolve_validate_c` and the string
twin). The parsed module lowers to `ktreesLowered fs` (`KTreesPipeline.lowerKTrees_of_ktreesElabsTo`,
`KTreesLowerBridge.ktreesElabsTo_of_depth`); that resolves (`KTreesValid.resolve_ktreesLowered_typed`)
to an output that production `Pipeline.validate` accepts for either custom-descriptors flag
(`KTreesValid.validate_ktrees_iff`). The premises are exactly those theorems' own: distinct export
names, `callsOk fs` (typed calls), and the depth bounds `elabDepth ≤ 99999`,
`depth + 2 ≤ Lower.dispatchFuel`. No caller fuel, and no success of any stage is assumed.

**The production pipeline** (`parseBytes_toOutput_c`, `parseString_toOutput_c`). The same
parse, then production `Pipeline.toOutput {}`, gives exactly `Resolve.module_ {} (ktreesLowered fs)`.
This applies the merged `SourceKTrees.toOutput_of_same` to the parse above. The premises are
`toOutput_of_same`'s: distinct export names, `callsOk fs`, and the existing structural depth caps
`elabDepth ≤ 99999` (elaborator) and `depth + 2 ≤ Lower.dispatchFuel` (production dispatcher).
These caps bound tree depth; they are not bounds on the size of the source text, and there is no
caller-selected fuel.

**Remaining gap.** `CExpr` also has `f()` (`nil`), calls with other arities and bare function
names (`fn`); `KTree` has only two-argument calls, so these have a source round trip but no
lowering, resolution or validation model yet. `STree`, blocks, floats and labelled arguments are
outside both families.
-/

@[expose] public section

namespace Silmaril.Wasm.Wax.Full.Decompile.Param.CExprKTrees

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Decompile Silmaril.Wasm.Wax.Full.Decompile.Param
open Silmaril.Wasm.Wax.Full.Decompile.Param.CExprParse
open Silmaril.Wasm.Wax.Full.Decompile.Param.FieldRoundTrip
open Silmaril.Wasm.Wax.Full.Decompile.Param.SourceModule

/-- A tree and its `CExpr` have the same Wax expression. -/
theorem wax_toC {t : Silmaril.Wasm.IntType} (k : KTree t) : (toC k).wax = k.wax :=
  Proofs.Wasm.Wax.Full.Decompile.Param.CExprKTrees.wax_toC k

/-- Every decompiler function name `f_i` lexes as one identifier before `:`. -/
theorem identOk_funcName (i : Nat) : IdentOk (Convert.funcName i) ':' = true :=
  Proofs.Wasm.Wax.Full.Decompile.Param.CExprKTrees.identOk_funcName i

/-- Every field of the profile is a round-trip field or a supported function field. -/
theorem supported_ktreesRts (fs : List (String × KFn)) :
    ∀ p ∈ ktreesRts fs, FieldRT p.1 p.2 ∨ SupportedFn p :=
  Proofs.Wasm.Wax.Full.Decompile.Param.CExprKTrees.supported_ktreesRts fs

/-- The fields' targets are the profile AST. -/
theorem targets_ktreesRts (fs : List (String × KFn)) :
    (ktreesRts fs).map (fun p => p.1.target) = ktreesAst fs :=
  Proofs.Wasm.Wax.Full.Decompile.Param.CExprKTrees.targets_ktreesRts fs

/-- **Render, then `parseString`**, through the `CExpr` statement family. -/
theorem parseString_render_ktreesAst_c (fs : List (String × KFn)) :
    ∃ s p, Render.render (ktreesAst fs) = .ok s ∧ parseString s = .ok p ∧
      relocModule Loc.dummy p = ktreesAst fs :=
  Proofs.Wasm.Wax.Full.Decompile.Param.CExprKTrees.parseString_render fs

/-- **Render, then `parseBytes` of the UTF-8**, through the `CExpr` statement family. -/
theorem parseBytes_render_ktreesAst_c (fs : List (String × KFn)) :
    ∃ s p, Render.render (ktreesAst fs) = .ok s ∧ parseBytes s.toUTF8 = .ok p ∧
      relocModule Loc.dummy p = ktreesAst fs :=
  parseString_render_ktreesAst_c fs

/-- **Source string to a validated output**: render, `parseString`, lower, resolve, validate. -/
theorem parseString_lower_resolve_validate_c (fs : List (String × KFn))
    (hnd : (fs.map Prod.fst).Nodup) (hcalls : callsOk fs = true)
    (hd : ∀ p ∈ fs, p.2.2.elabDepth ≤ 99999 ∧ p.2.2.depth + 2 ≤ Lower.dispatchFuel) :
    ∃ s p o, Render.render (ktreesAst fs) = .ok s ∧ parseString s = .ok p ∧
      relocModule Loc.dummy p = ktreesAst fs ∧ Lower.lowerModule p = .ok (ktreesLowered fs) ∧
      Resolve.module_ {} (ktreesLowered fs) = .ok o ∧ ∀ cd, Pipeline.validate cd o = .ok () :=
  let ⟨s, p, hr, hp, hl⟩ := parseString_render_ktreesAst_c fs
  let ⟨o, hlo, ho, hv⟩ :=
    Proofs.Wasm.Wax.Full.Decompile.Param.CExprKTrees.lower_resolve_validate fs hnd hcalls hd hl
  ⟨s, p, o, hr, hp, hl, hlo, ho, hv⟩

/-- **Source bytes to a validated output**: render, `parseBytes`, lower, resolve, validate. -/
theorem parseBytes_lower_resolve_validate_c (fs : List (String × KFn))
    (hnd : (fs.map Prod.fst).Nodup) (hcalls : callsOk fs = true)
    (hd : ∀ p ∈ fs, p.2.2.elabDepth ≤ 99999 ∧ p.2.2.depth + 2 ≤ Lower.dispatchFuel) :
    ∃ s p o, Render.render (ktreesAst fs) = .ok s ∧ parseBytes s.toUTF8 = .ok p ∧
      relocModule Loc.dummy p = ktreesAst fs ∧ Lower.lowerModule p = .ok (ktreesLowered fs) ∧
      Resolve.module_ {} (ktreesLowered fs) = .ok o ∧ ∀ cd, Pipeline.validate cd o = .ok () :=
  parseString_lower_resolve_validate_c fs hnd hcalls hd

/-- **Source bytes through production `Pipeline.toOutput {}`**, via the `CExpr` family parse. -/
theorem parseBytes_toOutput_c (fs : List (String × KFn))
    (hnd : (fs.map Prod.fst).Nodup) (hcalls : callsOk fs = true)
    (hd : ∀ p ∈ fs, p.2.2.elabDepth ≤ 99999 ∧ p.2.2.depth + 2 ≤ Lower.dispatchFuel) :
    ∃ s p o, Render.render (ktreesAst fs) = .ok s ∧ parseBytes s.toUTF8 = .ok p ∧
      Pipeline.toOutput {} p = .ok o ∧ Resolve.module_ {} (ktreesLowered fs) = .ok o :=
  let ⟨s, p, hr, hp, hl⟩ := parseBytes_render_ktreesAst_c fs
  let ⟨o, ho, hres⟩ := SourceKTrees.toOutput_of_same hnd hcalls hd
    (Proofs.Wasm.Wax.Full.Decompile.Param.CExprKTrees.same_of_reloc hl)
  ⟨s, p, o, hr, hp, ho, hres⟩

/-- **Source string through production `Pipeline.toOutput {}`**, via the `CExpr` family parse. -/
theorem parseString_toOutput_c (fs : List (String × KFn))
    (hnd : (fs.map Prod.fst).Nodup) (hcalls : callsOk fs = true)
    (hd : ∀ p ∈ fs, p.2.2.elabDepth ≤ 99999 ∧ p.2.2.depth + 2 ≤ Lower.dispatchFuel) :
    ∃ s p o, Render.render (ktreesAst fs) = .ok s ∧ parseString s = .ok p ∧
      Pipeline.toOutput {} p = .ok o ∧ Resolve.module_ {} (ktreesLowered fs) = .ok o :=
  parseBytes_toOutput_c fs hnd hcalls hd

end Silmaril.Wasm.Wax.Full.Decompile.Param.CExprKTrees
