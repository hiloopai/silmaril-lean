module

public import Silmaril.Formats.Email.IMF.FieldValues.Contract

/-! # Unstructured field bodies (§§3.2.5, 4.1, verified EID 1905)

The observation is the original octets, including folds and obsolete controls.
No Unicode or encoded-word decoding takes place.
-/

@[expose] public section

namespace Silmaril.Formats.Email.IMF.FieldValues

open Surface (lex raw fws optional concat obs)

def vchar (b : UInt8) : Bool := 33 ≤ b && b ≤ 126
def wsp (b : UInt8) : Bool := b == 32 || b == 9

/-- NUL / obs-NO-WS-CTL / VCHAR. DEL is included. -/
def obsUtext (b : UInt8) : Bool :=
  b ≤ 127 && !wsp b && b != 10 && b != 13

abbrev Visible := { b : UInt8 // vchar b }
abbrev Wsp := { b : UInt8 // wsp b }

inductive UtextOrFws where
  | text (b : { b : UInt8 // obsUtext b })
  | visible (scalar : Octets)
  | space (source : Octets)

def UtextOrFws.surface : UtextOrFws → Surface
  | .text b => raw [b.val]
  | .visible s => lex .vchar ⟨s, s⟩
  | .space s => fws s

/-- One iteration of the corrected §4.1 repetition. The first alternative
requires a nonempty run of obs-utext / FWS after its leading CRs. -/
inductive ObsUnstructRun where
  | text (crs : Nat) (first : UtextOrFws) (rest : List UtextOrFws)
  | lineFeeds (additional : Nat)

def ObsUnstructRun.surface : ObsUnstructRun → Surface
  | .text n x xs => raw (List.replicate n 13) ++ x.surface ++ concat (xs.map UtextOrFws.surface)
  | .lineFeeds n => raw (List.replicate (n + 1) 10)

inductive Unstructured where
  | modern (text : List (Option Octets × Visible)) (trailing : List Wsp)
  /-- Profile-dependent VCHAR, including a complete UTF8-non-ascii scalar under RFC 6532. -/
  | scalars (text : List (Option Octets × Octets)) (trailing : List Wsp)
  | obsolete (runs : List ObsUnstructRun) (trailingCR : Nat)

def Unstructured.surface : Unstructured → Surface
  | .modern xs ws =>
    concat (xs.map fun (s, b) => optional fws s ++ raw [b.val]) ++ raw (ws.map Subtype.val)
  | .scalars xs ws =>
    concat (xs.map fun (s, c) => optional fws s ++ lex .vchar ⟨c, c⟩) ++ raw (ws.map Subtype.val)
  | .obsolete xs n => obs (concat (xs.map ObsUnstructRun.surface) ++ raw (List.replicate n 13))

def unstructured : Production Unstructured Octets :=
  ⟨Unstructured.surface, fun w => some w.surface.bytes⟩

end Silmaril.Formats.Email.IMF.FieldValues
