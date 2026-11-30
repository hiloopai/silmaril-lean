module

public import Silmaril.ProofFormats.ProblemRepresentation.Defs
public import Silmaril.Logic.SAT.CNF.Defs
public import Silmaril.Logic.Smt.Lra.Script.Defs

@[expose] public section

namespace Silmaril.ProofFormats.ProblemRepresentation

open Silmaril.Formats (PER)

namespace Dimacs

open Silmaril.Logic.SAT

/-- A token stream represents a formula only if it ends at a clause boundary. -/
def decodeStream? (tokens : List Int) : Option CNF :=
  match Silmaril.Logic.SAT.Dimacs.read tokens with
  | (formula, []) => some formula
  | (_, _ :: _) => none

/-- Nonempty fields separated by an ASCII space, tab, or carriage return. -/
def lineFields (line : List UInt8) : List (List UInt8) :=
  (line.splitOnP (fun c => c == 32 || c == 9 || c == 13)).filter (! ·.isEmpty)

/-- Nonempty unsigned decimal token. -/
def naturalToken? (token : List UInt8) : Option Nat :=
  if token.isEmpty then none else token.foldlM (fun n d =>
    if 48 ≤ d && d ≤ 57 then some (10 * n + (d.toNat - 48)) else none) 0

/-- Signed decimal with a single spelling for zero and no leading zeros. -/
def literalToken? : List UInt8 → Option Int
  | 45 :: d :: rest =>
      if d == 48 then none else (naturalToken? (d :: rest)).map (fun n => -(n : Int))
  | 48 :: _ :: _ => none
  | token => (naturalToken? token).map Int.ofNat

/-- Read the ASCII, headered CNF profile into the existing SAT core. Skip blank
lines and preamble comment lines. Check the declared counts and variable bound.
A clause can span lines, or share a line with another clause. -/
def parse? (text : String) : Option CNF := do
  let lines := (text.toUTF8.data.toList.splitOnP (· == 10)).map lineFields |>.filter (! ·.isEmpty)
  let header :: body := lines.dropWhile (fun fields => fields.head? == some [99]) | none -- c
  let [[112], [99, 110, 102], vars, clauses] := header | none -- p cnf
  let vars ← naturalToken? vars
  let clauses ← naturalToken? clauses
  let tokens ← body.flatten.mapM literalToken?
  let formula ← decodeStream? tokens
  if formula.length == clauses && tokens.all (fun n => n.natAbs ≤ vars) then
    some formula
  else none

def holds (formula : CNF) (assignment : Assignment) : Prop := formula.eval assignment = true

def per : PER String := PER.ofDecoder parse?

def semanticPER : PER String := (modelPER holds).decodePull parse?

/-- Literal occurrences, with multiplicity. Header fields and terminators are excluded. -/
def literals (formula : CNF) : Nat := (formula.map List.length).sum

end Dimacs

namespace Smt

open Silmaril.Logic.Smt.Lra

/-- The existing single-query, piecewise-affine Bool/Real script frontend. -/
abbrev parse? := Script.parse?

noncomputable def holds (sentence : Script.Sentence) (model : Model) : Prop :=
  sentence.assertions.Holds model

def per : PER String := PER.ofDecoder parse?

def semanticPER : PER String := (modelPER holds).decodePull parse?

end Smt
end Silmaril.ProofFormats.ProblemRepresentation
