module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.Writes.Defs

@[expose] public section

/-! # A trailing `return` of a value

`ReifiesR C code nt ws x pre w` says that `code` decompiles as a function body's trailing
`return` of a value of type `nt` that writes the locals `ws`. The function result must be `[nt]`.
* **Check:** production `checkSeq`, against the function result `[nt]` as goal, accepts `code`
  with nothing after it. It returns the goal, the written locals `ws`, and no consumed `BOT`s.
  After `return` the validator is in polymorphic mode on an empty stack. The end of the body
  then closes the goal with one `BOT` pad (`endPad`).
* **Fold:** the fold pushes one statement entry `(x, 0)`.
* **Conversion:** conversion gives `pre` then the statement `w`.

**Scope.** The `return` is the last instruction of the body. Nothing follows it (no dead code),
and the body does not fall through. Its result is the returned value. These are claims about
production validation, the fold and conversion only. They make no claim about semantic
equivalence, text or bytes. -/

namespace Silmaril.Wasm.Wax.Full.Decompile.Param

open Silmaril.Wasm Silmaril.Wasm.Validation Silmaril.Wasm.Wax.Full.Decompile

/-- `code` decompiles as a trailing `return` of a value of type `nt` writing `ws`. -/
structure ReifiesR (C : Context) (code : List Silmaril.Wasm.Instr) (nt : Silmaril.Wasm.NumType)
    (ws : List Nat) (x : Fold.Term) (pre : List (Wax.Full.Instr Loc)) (w : Wax.Full.Instr Loc) :
    Prop where
  check : ∀ S : List CValType,
    checkSeq atomC tyOkC C S false (some [Ty.num nt]) code =
      withWrites ws (some ([Ty.num nt], [], 0))
  fold : ∀ (S : List CValType) (stk : List Fold.Entry),
    Fold.foldSeq Stack.oracle ⟨C, S, false⟩ stk code = (x, 0) :: stk
  conv : ∀ (tys : List Silmaril.Wasm.SubType) (d : Nat), Convert.term tys d x = .ok (pre, w, [])

/-- Production's Wax statement for `return` of `w`. -/
def returnWax (w : Wax.Full.Instr Loc) : Wax.Full.Instr Loc := Convert.mk (.return_ (some w))

end Silmaril.Wasm.Wax.Full.Decompile.Param
