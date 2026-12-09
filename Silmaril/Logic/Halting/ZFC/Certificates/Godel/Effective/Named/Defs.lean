module

public import Silmaril.Logic.Halting.ZFC.Certificates.Godel.Defs

/-! # Numeric analysis of named formulas

The outer result tests the named grammar and the finite name scope. On success
it returns every syntactic occurrence, including binders, and the scoped code
if every free occurrence has an assignment.
-/

public section

namespace Silmaril.Logic.Halting.ZFC.Certificates.Godel

private abbrev NamedQuery := Nat × List (Option Nat)
private abbrev NamedSummary := List Nat × Option Nat

private def bindAssignment (images : List (Option Nat)) (name : Nat) : List (Option Nat) :=
  (images.map (Option.map Nat.succ)).set name (some 0)

private def namedChildren (query : NamedQuery) : List NamedQuery :=
  let (code, images) := query
  let tag := code % 32
  let payload := code / 32
  if tag = 3 then [(payload, images)]
  else if 4 ≤ tag ∧ tag ≤ 7 then
    let parts := payload.unpair
    [(parts.1, images), (parts.2, images)]
  else if tag = 8 ∨ tag = 9 then
    let parts := payload.unpair
    [(parts.2, bindAssignment images parts.1)]
  else []

private def scopedNode (tag payload : Nat) : Nat := 32 * payload + tag

private def namedAtom (tag : Nat) (images : List (Option Nat)) (x y : Nat) : Option NamedSummary :=
  if x < images.length ∧ y < images.length then
    some ([x, y], (images.getD x none).bind fun a =>
      (images.getD y none).map fun b => scopedNode tag (Nat.pair a b))
  else none

private def namedUnary (tag : Nat) (child : Option NamedSummary) :
    Option NamedSummary :=
  child.map fun p => (p.1, p.2.map (scopedNode tag))

private def namedBinary (tag : Nat) (left right : Option NamedSummary) : Option NamedSummary :=
  left.bind fun p => right.map fun q =>
    (p.1 ++ q.1, p.2.bind fun p' => q.2.map fun q' => scopedNode tag (Nat.pair p' q'))

private def namedBinder (tag : Nat) (images : List (Option Nat)) (name : Nat)
    (child : Option NamedSummary) : Option NamedSummary :=
  if name < images.length then
    child.map fun p => (p.1 ++ [name], p.2.map (scopedNode tag))
  else none

private def namedResult (query : NamedQuery) (children : List (Option NamedSummary)) :
    Option NamedSummary :=
  let (code, images) := query
  let tag := code % 32
  let payload := code / 32
  if tag = 1 ∨ tag = 2 then
    let parts := payload.unpair
    namedAtom (tag + 1) images parts.1 parts.2
  else if tag = 3 then namedUnary 4 (children.getD 0 none)
  else if 4 ≤ tag ∧ tag ≤ 7 then
    namedBinary (tag + 1) (children.getD 0 none) (children.getD 1 none)
  else if tag = 8 ∨ tag = 9 then
    namedBinder (tag + 1) images payload.unpair.1 (children.getD 0 none)
  else none

private def summarizeQuery (query : NamedQuery) : Option NamedSummary :=
  namedResult query ((namedChildren query).map fun child =>
    if _h : child.1 < query.1 then summarizeQuery child else none)
termination_by query.1

/-- Analyze a raw named formula using the supplied partial assignment in name order. -/
def summarizeNamed (images : List (Option Nat)) (code : Nat) : Option (List Nat × Option Nat) :=
  summarizeQuery (code, images)

/-- Erase the finite scope proofs from a native partial assignment. -/
def assignmentImages {k n : Nat} (σ : Fin k → Option (Fin n)) : List (Option Nat) :=
  List.ofFn fun i => (σ i).map Fin.val

end Silmaril.Logic.Halting.ZFC.Certificates.Godel
