module

public import Silmaril.Logic.Lem.Recursion.Source.Written.Whole
public import Silmaril.Logic.Lem.Recursion.Source.Tests

/-! # A selected simultaneous group and a self-demanding guard -/

@[expose] public section
namespace Silmaril.Logic.Lem.Recursion.Source.Written.Examples
open Core Elaboration

def start := World.start (policy .hol) TypeModel.unit

def prepare (fs : List Surface.File) : Option (Scope × Surface.Decl × Publication) := do
  let [f] := fs | none
  let lay ← (layoutWith (hooks .hol TypeModel.unit).plan .hol
    (origin f) 100 (fileScope [] start f "Example") f.decls).toOption
  let [.install s d p] := lay.val.2 | none
  return (s, d, p)

def parsed (text : String) := parseSources [("example.lem", text)]

def admits (fs : List Surface.File) : Bool := Id.run do
  let some (s, d, p) := prepare fs | return false
  let .ok x := Source.check start s .hol 100 d | return false
  return decide (p = {values := x.accepted.header.names}) && (Reconstruction.Whole.operands d.val).length == 3

def positive := Tests.delegated

def HasTrees (text : String) : Prop :=
  ∃ fs s d p, parsed text = .ok fs ∧ prepare fs = some (s, d, p) ∧
    (Reconstruction.Whole.operands d.val).length = 3 ∧
    ∃ (x : Selected start s .hol d), Source.check start s .hol 100 d = .ok x ∧
      ∃ u : Reconstruction.Whole.Installation (GroupContract .hol)
        (.install start x.accepted.primitives rfl) s d p, Aligned .hol u

def negative := "val loop : list bool -> bool
let rec loop xs = if loop xs then false else true"

end Silmaril.Logic.Lem.Recursion.Source.Written.Examples
