module

import Silmaril.Wasm.Binaryen.Exe.EncodeInstrsAppendThms

namespace Silmaril.Wasm.Binaryen.Exe.EncodeInstrsAppendTests

open Silmaril.Wasm

example (i : Instr) (is : List Instr) :
    encInstrs (i :: is) = match encInstr i, encInstrs is with
      | .ok b, .ok bs => .ok (b ++ bs)
      | .error e, _ => .error e
      | _, .error e => .error e :=
  encInstrs_cons_eq i is

example (xs ys : List Instr) :
    encInstrs (xs ++ ys) = match encInstrs xs, encInstrs ys with
      | .ok a, .ok b => .ok (a ++ b)
      | .error e, _ => .error e
      | _, .error e => .error e :=
  encInstrs_append_eq xs ys

example {xs ys : List Instr} {a b : List UInt8}
    (hx : encInstrs xs = .ok a) (hy : encInstrs ys = .ok b) :
    encInstrs (xs ++ ys) = .ok (a ++ b) :=
  encInstrs_append_ok hx hy

end Silmaril.Wasm.Binaryen.Exe.EncodeInstrsAppendTests
