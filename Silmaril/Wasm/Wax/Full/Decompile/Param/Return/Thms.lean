module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.Return.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.Param.Writes.Defs
import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamReturn

@[expose] public section

/-! # A trailing `return` of a value: validation, fold and conversion

* `check_return_end`: production validation of a trailing `return`, from any stack ending in the
  returned value. With the function result `[nt]` as goal, it returns that goal, writes nothing
  and consumes no `BOT`s. That holds because the polymorphic state after `return`, on an empty
  stack, closes the goal with one `BOT` pad.
* `reifiesR_return`: a value `ReifiesW C ca nt ws xa pa wa` followed by `return`, in a function
  whose result is `[nt]`, decompiles as the statement `return wa` after the value's prefix `pa`.

* `forest_seq_return`: a body of statements (`ReifiedS`) followed by a trailing `return`
  checks against the function result with the statements' and the return's writes. It folds to
  the statements' trees then the return's tree. Conversion gives each statement's prefix and
  statement, then the return's prefix and `return w`.

**Scope.** The body ends at the `return`: no dead code follows it, and the body does not fall
through. These are decompiler claims about production validation, the fold and conversion. They
are not semantic, text or byte claims. -/

namespace Silmaril.Wasm.Wax.Full.Decompile.Param

open Silmaril.Wasm Silmaril.Wasm.Validation Silmaril.Wasm.Wax.Full.Decompile

/-- **Validation of a trailing `return`.** -/
theorem check_return_end (C : Context) (S : List CValType) (nt : Silmaril.Wasm.NumType)
    (hr : C.return_ = some [Ty.num nt]) :
    checkSeq atomC tyOkC C (S ++ [Ty.num nt]) false (some [Ty.num nt]) [.return_] =
      some ([Ty.num nt], [], 0) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.ReturnP.check_return_end C S nt hr

/-- **A trailing `return` of a value decompiles as `return w`.** -/
theorem reifiesR_return {C : Context} {ca : List Silmaril.Wasm.Instr}
    {nt : Silmaril.Wasm.NumType} {ws : List Nat} {xa : Fold.Term} {pa : List (Wax.Full.Instr Loc)}
    {wa : Wax.Full.Instr Loc}
    (hr : C.return_ = some [Ty.num nt]) (ha : ReifiesW C ca nt ws xa pa wa) :
    ReifiesR C (ca ++ [.return_]) nt ws (.node (Fold.head .return_) 0 [xa] []) pa
      (returnWax wa) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.ReturnP.reifiesR_return hr ha

/-- **Statements, then a trailing `return`**: check, fold and conversion of the whole body. -/
theorem forest_seq_return {C : Context} (ss : List (ReifiedS C)) {cr : List Silmaril.Wasm.Instr}
    {nt : Silmaril.Wasm.NumType} {wr : List Nat} {xr : Fold.Term} {pr : List (Wax.Full.Instr Loc)}
    {r : Wax.Full.Instr Loc} (hr : ReifiesR C cr nt wr xr pr r) :
    (∀ S : List CValType,
      checkSeq atomC tyOkC C S false (some [Ty.num nt]) (ss.flatMap (·.code) ++ cr) =
        withWrites (ss.flatMap (·.ws) ++ wr) (some ([Ty.num nt], [], 0))) ∧
    Fold.fold Stack.oracle ⟨C, [], false⟩ (ss.flatMap (·.code) ++ cr) = ss.map (·.term) ++ [xr] ∧
    (∀ (tys : List Silmaril.Wasm.SubType) (d : Nat),
      Convert.forest tys d (ss.map (·.term) ++ [xr]) =
        .ok (ss.flatMap (fun s => s.pre ++ [s.wax]) ++ pr ++ [r], [])) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.ReturnP.forest_seq_return ss hr

end Silmaril.Wasm.Wax.Full.Decompile.Param
