module

public import Silmaril.Wasm.Binaryen.Exe.Encode
import Silmaril.Proofs.Wasm.Binaryen.Exe.EncodeCodeGuard

@[expose] public section

namespace Silmaril.Wasm.Binaryen.Exe

open Silmaril.Wasm

theorem encCode_ok_of_parts {f : Func} {l e : List UInt8}
    (hlocals : encLocals f.locals = .ok l)
    (hbody : encExpr f.body = .ok e)
    (hlocalsBound : f.locals.length < 2 ^ 32)
    (hcodeBound : (l ++ e).length < 2 ^ 32) :
    ∃ out, encCode f = .ok out :=
  Proofs.Wasm.Binaryen.Exe.encCode_ok_of_parts hlocals hbody hlocalsBound hcodeBound

theorem encCode_eq_of_parts {f : Func} {l e : List UInt8}
    (hlocals : encLocals f.locals = .ok l)
    (hbody : encExpr f.body = .ok e)
    (hlocalsBound : f.locals.length < 2 ^ 32)
    (hcodeBound : (l ++ e).length < 2 ^ 32) :
    encCode f = .ok (encU (l ++ e).length ++ (l ++ e)) :=
  Proofs.Wasm.Binaryen.Exe.encCode_eq_of_parts hlocals hbody hlocalsBound hcodeBound

end Silmaril.Wasm.Binaryen.Exe
