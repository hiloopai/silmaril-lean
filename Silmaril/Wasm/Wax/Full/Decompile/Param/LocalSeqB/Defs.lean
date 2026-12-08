module

public import Silmaril.Wasm.Wax.Full.Compile.Validate.DeclBot.Defs

/-! # Declared-local code in Wax's declarative validator: definitions

Vocabulary for typing straight-line function bodies that read and write locals in `DeclBot`'s
`SeqB`, the declarative judgement with bottom types. It is independent of any decompiler model:
everything is stated over a validator context `C`, a value type `v` and resolved code.

* `LocalsAt C v n`: the locals `0, …, n-1` of `C` all have type `v`.
* `Pushes C v c`: from **any** initialization array and any stack prefix, `c` pushes one `v` and
  leaves the initialization array unchanged. Expression code built from `local.get` of
  defaultable locals, constants, operators and calls has this form.
* `writesCode ws`: the writes `ws`, each value code followed by `local.set` of its local.
* `writesInit ι ws`: the initialization array after those writes.
-/

@[expose] public section

namespace Silmaril.Wasm.Wax.Full.Decompile.Param

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Validate

/-- The locals `0, …, n-1` of `C` all have type `v`. -/
def LocalsAt (C : Ctx) (v : Target.BValType) (n : Nat) : Prop :=
  ∀ k < n, C.locals[k]? = some v

/-- From any initialization array and stack prefix, `c` pushes one `v`, leaving the array. -/
def Pushes (C : Ctx) (v : Target.BValType) (c : List Target.BInstr) : Prop :=
  ∀ (ι : Init) (pre : List Opd), SeqB C ι c pre (pre ++ [.val v]) ι

/-- The writes `ws`: each value code, then `local.set` of its local. -/
def writesCode (ws : List (Nat × List Target.BInstr)) : List Target.BInstr :=
  ws.flatMap fun w => w.2 ++ [.localSet w.1]

/-- The initialization array after the writes `ws`. -/
def writesInit (ι : Init) (ws : List (Nat × List Target.BInstr)) : Init :=
  ws.foldl (fun ι w => ι.setIfInBounds w.1 true) ι

end Silmaril.Wasm.Wax.Full.Decompile.Param
