module

public import Silmaril.Wasm.Binaryen.Exe.Encode

@[expose] public section

namespace Silmaril.Proofs.Wasm.Binaryen.Exe

open Silmaril.Wasm
open Silmaril.Wasm.Binaryen.Exe

theorem except_ok_bind {ε α β : Type} (x : α) (f : α → Except ε β) :
    (Except.ok x >>= f) = f x := by
  rfl

/-- Production `encCode` succeeds when its component encodings and both strict u32 guards
are supplied explicitly. -/
theorem encCode_ok_of_parts {f : Func} {l e : List UInt8}
    (hlocals : encLocals f.locals = .ok l)
    (hbody : encExpr f.body = .ok e)
    (hlocalsBound : f.locals.length < 2 ^ 32)
    (hcodeBound : (l ++ e).length < 2 ^ 32) :
    ∃ out, encCode f = .ok out := by
  refine ⟨encU (l ++ e).length ++ (l ++ e), ?_⟩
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

end Silmaril.Proofs.Wasm.Binaryen.Exe
