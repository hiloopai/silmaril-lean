module

public import Silmaril.Wasm.Binaryen.Exe.Encode
import Silmaril.Proofs.Wasm.Binaryen.Exe.EncodeInstrsAppend

@[expose] public section

namespace Silmaril.Wasm.Binaryen.Exe

open Silmaril.Wasm

theorem encInstrs_cons_eq (i : Instr) (is : List Instr) :
    encInstrs (i :: is) = match encInstr i, encInstrs is with
      | .ok b, .ok bs => .ok (b ++ bs)
      | .error e, _ => .error e
      | _, .error e => .error e :=
  Proofs.Wasm.Binaryen.Exe.encInstrs_cons_eq i is

theorem encInstrs_append_eq (xs ys : List Instr) :
    encInstrs (xs ++ ys) = match encInstrs xs, encInstrs ys with
      | .ok a, .ok b => .ok (a ++ b)
      | .error e, _ => .error e
      | _, .error e => .error e :=
  Proofs.Wasm.Binaryen.Exe.encInstrs_append_eq xs ys

theorem encInstrs_append_ok {xs ys : List Instr} {a b : List UInt8}
    (hx : encInstrs xs = .ok a) (hy : encInstrs ys = .ok b) :
    encInstrs (xs ++ ys) = .ok (a ++ b) :=
  Proofs.Wasm.Binaryen.Exe.encInstrs_append_ok hx hy

end Silmaril.Wasm.Binaryen.Exe
