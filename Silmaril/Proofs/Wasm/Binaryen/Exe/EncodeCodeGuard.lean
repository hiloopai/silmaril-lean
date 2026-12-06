module

public import Silmaril.Wasm.Binaryen.Exe.Encode

@[expose] public section

namespace Silmaril.Proofs.Wasm.Binaryen.Exe

open Silmaril.Wasm
open Silmaril.Wasm.Binaryen.Exe

/- Production `encCode` returns the explicit code-entry bytes under its component and guard
premises. -/
theorem encCode_eq_of_parts {f : Func} {l e : List UInt8}
    (hlocals : encLocals f.locals = .ok l)
    (hbody : encExpr f.body = .ok e)
    (hlocalsBound : f.locals.length < 2 ^ 32)
    (hcodeBound : (l ++ e).length < 2 ^ 32) :
    encCode f = .ok (encU (l ++ e).length ++ (l ++ e)) := by
  unfold encCode
  split
  · rw [hlocals, hbody]
    change (do
      let n ← encU32 (l ++ e).length
      pure (n ++ (l ++ e))) =
      Except.ok (encU (l ++ e).length ++ (l ++ e))
    unfold encU32
    split
    · rfl
    · contradiction
  · contradiction

theorem encCode_ok_of_parts {f : Func} {l e : List UInt8}
    (hlocals : encLocals f.locals = .ok l)
    (hbody : encExpr f.body = .ok e)
    (hlocalsBound : f.locals.length < 2 ^ 32)
    (hcodeBound : (l ++ e).length < 2 ^ 32) :
    ∃ out, encCode f = .ok out :=
  ⟨_, encCode_eq_of_parts hlocals hbody hlocalsBound hcodeBound⟩

end Silmaril.Proofs.Wasm.Binaryen.Exe
