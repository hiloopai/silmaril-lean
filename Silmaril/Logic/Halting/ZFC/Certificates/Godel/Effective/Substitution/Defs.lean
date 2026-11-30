module

public import Silmaril.Logic.Halting.ZFC.Certificates.Godel.Defs

/-! # Capture-avoiding substitution on numeric formula codes

Terms in the native calculus are variable indices. Renaming and simultaneous
substitution thus use the same operation. A finite list supplies the new index
for each old index. Crossing a binder fixes index zero and shifts every image.
-/

public section

namespace Silmaril.Logic.Halting.ZFC.Certificates.Godel

private abbrev SubstitutionQuery := Nat × List Nat

private def liftImages (images : List Nat) : List Nat := 0 :: images.map Nat.succ

private def substChildren (query : SubstitutionQuery) : List SubstitutionQuery :=
  let (code, images) := query
  let tag := code % 32
  let payload := code / 32
  if tag = 4 then [(payload, images)]
  else if 5 ≤ tag ∧ tag ≤ 8 then
    let fields := payload.unpair
    [(fields.1, images), (fields.2, images)]
  else if tag = 9 ∨ tag = 10 then [(payload, liftImages images)]
  else []

private def substNode (tag payload : Nat) : Nat := 32 * payload + tag

private def substResult (query : SubstitutionQuery) (children : List (Option Nat)) : Option Nat :=
  let (code, images) := query
  let tag := code % 32
  let payload := code / 32
  if tag = 1 then
    if payload = 0 then some code else none
  else if tag = 2 ∨ tag = 3 then
    let fields := payload.unpair
    images[fields.1]?.bind fun x =>
      images[fields.2]?.map fun y => substNode tag (Nat.pair x y)
  else if 5 ≤ tag ∧ tag ≤ 8 then
    (children.getD 0 none).bind fun p =>
      (children.getD 1 none).map fun q => substNode tag (Nat.pair p q)
  else if tag = 4 ∨ tag = 9 ∨ tag = 10 then
    (children.getD 0 none).map (substNode tag)
  else none

private def substQuery (query : SubstitutionQuery) : Option Nat :=
  substResult query ((substChildren query).map fun child =>
    if _h : child.1 < query.1 then substQuery child else none)
termination_by query.1

/-- Substitute or rename indices using entries in source-index order. A malformed formula or
an occurrence without an image fails. A well-scoped target requires in-scope images. -/
def substCode (images : List Nat) (code : Nat) : Option Nat := substQuery (code, images)

/-- Tabulate the numeric images of a native variable substitution. -/
def substitutionImages {source target : Nat} (σ : Fin source → Fin target) : List Nat :=
  List.ofFn fun i => (σ i).val

/-- Insert a fresh variable at the head of the given scope. -/
def weakenCode (scope code : Nat) : Option Nat :=
  substCode ((List.range scope).map Nat.succ) code

/-- Weaken every undischarged hypothesis, preserving its position in the context. -/
def weakenContext (scope : Nat) (context : List Nat) : Option (List Nat) :=
  context.foldr (fun code rest =>
    (weakenCode scope code).bind fun result => rest.map (List.cons result)) (some [])

/-- Instantiate a binder body with an in-scope variable. The body has one more variable
in scope than the result. -/
def instantiateCode (scope index body : Nat) : Option Nat :=
  if index < scope then substCode (index :: List.range scope) body else none

end Silmaril.Logic.Halting.ZFC.Certificates.Godel
