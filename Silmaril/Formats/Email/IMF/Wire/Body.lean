module

public import Silmaril.Formats.Email.IMF.Wire.Octets

/-! # The published RFC 5322 §4.1 obs-body production -/

@[expose] public section

namespace Silmaril.Formats.Email.IMF.Wire

open FieldValues

def bareBreaks (lf cr : Nat) : Octets := List.replicate lf 10 ++ List.replicate cr 13

/-- One outer repetition: CRLF or *LF *CR *((NUL / text) *LF *CR). -/
inductive BodyRun where
  | crlf
  | run (lf cr : Nat) (rest : List (UInt8 × Nat × Nat))

def BodyRun.source : BodyRun → Octets
  | .crlf => [13, 10]
  | .run lf cr xs => bareBreaks lf cr ++ xs.flatMap fun (b, l, r) => b :: bareBreaks l r

def BodyRun.valid : BodyRun → Bool
  | .crlf => true
  | .run _ _ xs => xs.all fun (b, _, _) => b == 0 || asciiChar .text b

def ObsBody (s : Octets) : Prop :=
  ∃ rs : List BodyRun, rs.flatMap BodyRun.source = s ∧ rs.all BodyRun.valid

end Silmaril.Formats.Email.IMF.Wire
