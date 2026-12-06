module

import Silmaril.Wasm.Binaryen.Exe.EncodeCodeGuardThms

namespace Silmaril.Wasm.Binaryen.Exe.EncodeCodeGuardTests

open Silmaril.Wasm

example {f : Func} {l e : List UInt8}
    (hlocals : encLocals f.locals = .ok l)
    (hbody : encExpr f.body = .ok e)
    (hlocalsBound : f.locals.length < 2 ^ 32)
    (hcodeBound : (l ++ e).length < 2 ^ 32) :
    ∃ out, encCode f = .ok out :=
  encCode_ok_of_parts hlocals hbody hlocalsBound hcodeBound

example {f : Func} {l e : List UInt8}
    (hlocals : encLocals f.locals = .ok l)
    (hbody : encExpr f.body = .ok e)
    (hlocalsBound : f.locals.length < 2 ^ 32)
    (hcodeBound : (l ++ e).length < 2 ^ 32) :
    encCode f = .ok (encU (l ++ e).length ++ (l ++ e)) :=
  encCode_eq_of_parts hlocals hbody hlocalsBound hcodeBound

end Silmaril.Wasm.Binaryen.Exe.EncodeCodeGuardTests
