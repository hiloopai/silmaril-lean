module

public import Silmaril.Wasm.Binaryen.Toolkit.WatSyntaxTotal.CallGlobal.Defs
public import Silmaril.Wasm.Binaryen.Toolkit.WatSyntaxTotal.LoopBranch.Thms
import Silmaril.Proofs.Wasm.Binaryen.Toolkit.WatSyntaxTotal.CallGlobal.Readback

/-! # `return`, `call` and global access: read-back

* **context-independent read-back** (`callInstr_bounded`): `return`, `call x`, `global.get x`
  and `global.set x` for every index, alongside #8618's instructions, nested arbitrarily. No
  index-scope hypothesis is needed or assumed.
* **module read-back**: `CallFunctionsExports` is included in #8595's
  `ReadbackGlobalsFuncsExports`; #8618's `LoopFunctionsExports` is included in it.
* **index scope, separate** (`ScopeOK`, `BodyInScope`): function, global, local and label
  indices against explicit counts. It is not a premise of any read-back theorem, and it fails
  outside the profile's forms (`not_scopeOK_brTable`) and for out-of-range calls
  (`not_scopeOK_call`).

Global mutability, operand stacks and result types are not checked: text read-back, not
validation.
-/

@[expose] public section

namespace Silmaril.Wasm.Binaryen.Toolkit.Wat.Total

open Silmaril Silmaril.Wasm Silmaril.Wasm.Text
open Silmaril.Formats.SExpEncoding.Wat

/-- Every `CallInstr` has a builder/parser inverse with separate fuels. -/
theorem callInstr_bounded {i : Instr} (h : CallInstr i) : BoundedPrefixInverse i :=
  Proofs.Wasm.Binaryen.Toolkit.WatSyntaxTotal.callInstr_bounded h

theorem callFunction_funcInverse {ds : List NumericDecl} {ims : List Import}
    {ms : List MemoryType} {gs : List Global} {fs : List Func} {es : List Export} {f : Func}
    (h : CallFunctionIn ds f) :
    FuncInverse (moduleContextAll (typeImportsMemoriesGlobalsFuncsExportsModule ds ims ms gs fs es))
      f :=
  Proofs.Wasm.Binaryen.Toolkit.WatSyntaxTotal.callFunction_funcInverse h

theorem callFunction_funcOK {ds : List NumericDecl} {ims : List Import}
    {ms : List MemoryType} {gs : List Global} {fs : List Func} {es : List Export} {f : Func}
    (h : CallFunctionIn ds f) :
    FuncOK (typeImportsMemoriesGlobalsFuncsExportsModule ds ims ms gs fs es) f :=
  Proofs.Wasm.Binaryen.Toolkit.WatSyntaxTotal.callFunction_funcOK h

/-- Every global and function condition is discharged. -/
theorem callFunctionsExports_member {m : Wasm.Module} (h : CallFunctionsExports m) :
    ReadbackGlobalsFuncsExports m :=
  Proofs.Wasm.Binaryen.Toolkit.WatSyntaxTotal.callFunctionsExports_member h

/-- #8618's profile is included. -/
theorem callFunctionsExports_of_loop {m : Wasm.Module} (h : LoopFunctionsExports m) :
    CallFunctionsExports m :=
  Proofs.Wasm.Binaryen.Toolkit.WatSyntaxTotal.callFunctionsExports_of_loop h

/-- **Executable round trip with every stage named.** -/
theorem callFunctionsExports_text_roundtrip {m : Wasm.Module} (h : CallFunctionsExports m) :
    ∃ x text, moduleSyntax? m = some x ∧ renderWatDocument? x = some text ∧
      sexpWatFullExec? .core3 text = some x ∧ Wat.parseSupported? x = some m :=
  readbackGlobalsFuncsExports_text_roundtrip (callFunctionsExports_member h)

/-- **Executable round trip.** -/
theorem callFunctionsExports_canonicalReadback {m : Wasm.Module} (h : CallFunctionsExports m) :
    canonicalReadback? m = some m :=
  readbackGlobalsFuncsExports_canonicalReadback (callFunctionsExports_member h)

theorem not_scopeOK_brTable {nf ng nl n : Nat} {ls : List LabelIdx} {l : LabelIdx} :
    ¬ ScopeOK nf ng nl n (.brTable ls l) :=
  Proofs.Wasm.Binaryen.Toolkit.WatSyntaxTotal.not_scopeOK_brTable

/-- A call to a function index at or beyond `nf` is out of scope. -/
theorem not_scopeOK_call {nf ng nl n : Nat} {x : FuncIdx} (hx : nf ≤ x.toNat) :
    ¬ ScopeOK nf ng nl n (.call x) :=
  Proofs.Wasm.Binaryen.Toolkit.WatSyntaxTotal.not_scopeOK_call hx

end Silmaril.Wasm.Binaryen.Toolkit.Wat.Total
