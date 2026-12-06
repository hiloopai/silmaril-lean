module

public import Silmaril.Wasm.Binaryen.Exe.Encode

@[expose] public section

namespace Silmaril.Proofs.Wasm.Binaryen.Exe

open Silmaril.Wasm
open Silmaril.Wasm.Binaryen.Exe

/-- The generated production cons equation, normalized to an explicit `Except` match. -/
theorem encInstrs_cons_eq (i : Instr) (is : List Instr) :
    encInstrs (i :: is) = match encInstr i, encInstrs is with
      | .ok b, .ok bs => .ok (b ++ bs)
      | .error e, _ => .error e
      | _, .error e => .error e := by
  rw [encInstrs.eq_2]
  cases encInstr i <;> cases encInstrs is <;> rfl

/-- All-result append equation for the production instruction encoder. -/
theorem encInstrs_append_eq (xs ys : List Instr) :
    encInstrs (xs ++ ys) = match encInstrs xs, encInstrs ys with
      | .ok a, .ok b => .ok (a ++ b)
      | .error e, _ => .error e
      | _, .error e => .error e := by
  induction xs with
  | nil =>
      rw [List.nil_append, encInstrs.eq_1]
      cases h : encInstrs ys <;> rfl
  | cons i is ih =>
      rw [List.cons_append, encInstrs_cons_eq, ih]
      rw [encInstrs_cons_eq]
      cases encInstr i <;> cases encInstrs is <;> cases encInstrs ys <;>
        simp_all [List.append_assoc]

/-- Successful append specialization used by bounded syntax-tree encoders. -/
theorem encInstrs_append_ok {xs ys : List Instr} {a b : List UInt8}
    (hx : encInstrs xs = .ok a) (hy : encInstrs ys = .ok b) :
    encInstrs (xs ++ ys) = .ok (a ++ b) := by
  rw [encInstrs_append_eq, hx, hy]

end Silmaril.Proofs.Wasm.Binaryen.Exe
