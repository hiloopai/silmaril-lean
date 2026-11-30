module

public import Silmaril.Logic.Halting.ZFC.Certificates.Godel.Defs
public import Mathlib.Computability.Primrec.List
import Silmaril.Proofs.Logic.Halting.ZFC.Certificates.GodelEffective

/-! # Primitive recursive operations on ZFC codes

The results cover numeric framing, scoped variable validation, and assignment decoding.
-/

public section

namespace Silmaril.Logic.Halting.ZFC.Certificates.Godel

/-- The decoder's outer tag and payload can be read by primitive recursive operations. -/
theorem tagAndPayload_prim : Primrec (fun code : Nat => (code % 32, code / 32)) :=
  (Primrec.nat_mod.comp Primrec.id (Primrec.const 32)).pair
    (Primrec.nat_div.comp Primrec.id (Primrec.const 32))

/-- Check a variable index with a varying scope size and return its numerical value. -/
theorem decodeName_prim :
    Primrec (fun input : Nat × Nat => (decodeName input.1 input.2).map Fin.val) :=
  Silmaril.Proofs.Logic.Halting.ZFC.Certificates.Godel.decodeName_prim

/-- Read and length-check a partial assignment to a fixed variable scope.
The input gives the required length followed by the list code. -/
theorem decodeAssignment_prim (n : Nat) :
    Primrec (fun input : Nat × Nat => (decodeAssignment n input.1 input.2).map Vector.toList) :=
  Silmaril.Proofs.Logic.Halting.ZFC.Certificates.Godel.decodeAssignment_prim n

end Silmaril.Logic.Halting.ZFC.Certificates.Godel
