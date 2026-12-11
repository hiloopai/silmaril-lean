module

import OriginalOrdering
meta import OriginalOrdering
import all Silmaril.Logic.Lem.Shallow.Standard
meta import Lean.Util.CollectAxioms
import Lean.Data.Json
import tests.lem.standard.Logical
meta import tests.lem.standard.Logical
import Silmaril.Logic.Lem.CrossTarget.Compound.Variants
meta import Silmaril.Logic.Lem.CrossTarget.Compound.Variants

/-! # Pinned ordering replay

Theorem `original` checks the source links, schemes and assertion labels.
`inspect` runs the agreement checks and evaluates each assertion separately.
-/

open Silmaril.Logic.Lem CrossTarget Elaboration
open Lean (Json toJson)
open Core Library.Structural

private def comp {n : Nat} (a b : Ty n) : Ty n :=
  .arr a (.arr b (.named Directives.Linker.OrderingTokens.head Fin.elim0 (fun _ => .bool)))

private def methods : List (Key × Scheme) :=
  [(["Basic_classes", "boolCompare"], ⟨0, comp .bool .bool⟩),
   (["Maybe", "maybeCompare"], ⟨2, .arr (comp (.param 0) (.param 1))
     (comp (Maybe.ty (.param 0)) (Maybe.ty (.param 1)))⟩),
   (["Either", "either_setElemCompare"], ⟨4, .arr (comp (.param 0) (.param 1))
     (.arr (comp (.param 2) (.param 3))
       (comp (Either.ty (.param 0) (.param 2)) (Either.ty (.param 1) (.param 3))))⟩)]

open scoped Shallow
set_option maxRecDepth 131072
set_option maxHeartbeats 8000000
private def schemes (w : World) := methods.map (fun m => (w.lookup m.1).map (·.1))
private def sources := (fun {ss} (_ : Shallow.Parsed ss) => ss) OriginalOrdering.parsed
variable (t : Surface.Target) (on : t = .hol ∨ t = .isabelle)
include on in
private theorem ok : (Standard.linkFiles t OriginalOrdering.parsed.val).toOption.isSome := by
  rcases on with rfl | rfl <;> lem_rfl
private def linked := OriginalOrdering.parsed.standard t (ok t on)
private theorem replay : Standard.linkSources t sources = .ok (linked t on) :=
  OriginalOrdering.parsed.standard_ok (ok t on)
attribute [local irreducible] linked

include on in
private theorem original :
    ∃ d, Standard.linkSources t sources = .ok d ∧
      (schemes d.development.world, d.development.claims.map (·.key)) =
        (methods.map (fun m => some m.2), OriginalOrdering.names) := by
  refine ⟨linked t on, replay t on, ?_⟩
  rcases on with rfl | rfl <;> lem_rfl

run_elab do
  for ax in ← Lean.collectAxioms ``original do
    unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
      throwError "unapproved axiom {ax}"

private def align {ss} (b : CrossTarget.Linked ss)
    (types : (world b.hol).types = (world b.isa).types) (name : String) : Except String (List Key) := do
  let prim := Compound.basis b types ++ Compound.variants b types ++
    [Compound.patternPair b types (.boolEq true), Compound.patternPair b types (.boolEq false)]
  let mut pairs := prim
  for (k, s) in methods do
    let some p := Compound.savedPair? prim types k | throw s!"no common body at {repr k}"
    unless p.val.scheme = s do throw s!"unexpected scheme at {repr k}"
    pairs := p.val :: pairs
  let keys := b.hol.development.claims.map (·.key) |>.filter (fun k => k.head? == some name)
  let selected {t} (d : Standard.Linked t ss) :=
    d.development.obligations.map (·.key) |>.filter (fun k => k.head? == some name)
  unless selected b.hol = keys ∧ selected b.isa = keys do
    throw "different named obligations"
  for k in keys do
    unless (Compound.named? b types pairs k 2).isSome do throw s!"claim mismatch {repr k}"
  return keys

-- Whole-file mathematical links may contain primitives with no evaluator.
-- Inspect their saved syntax only. Never run a claim on this profile.
private def whole (ss : Sources) (name : String) : Except String Json := do
  match h : CrossTarget.linkSources ss (profile := Tests.Standard.mathematical) with
  | .error e => throw (toString e)
  | .ok b =>
    let some t := b.typesEq? h (by simp only [Tests.Standard.mathematical_eq]; rfl)
      | throw "incompatible types"
    return toJson (← align b t.down name)

private def inspect (ss : Sources) (name : String) : Except String Json := do
  match h : CrossTarget.linkSources ss with
  | .error e => throw (toString e)
  | .ok b =>
    let some t := b.typesEq? h | throw "incompatible types"
    let _ ← align b t.down name
    let values {t} (d : Standard.Linked t ss) :=
      d.development.claims.map (fun c => (c.key, c.run))
    return toJson (values b.hol, values b.isa)

public def main (args : List String) : IO Unit := do
  let [path] := args | throw (IO.userError "expected ordering sources")
  let input ← IO.FS.readFile path
  let (altered, batches) : Sources × List (String × Sources) ←
    IO.ofExcept ((Json.parse input).bind Lean.fromJson?)
  IO.println (← IO.ofExcept (inspect sources "Client")).compress
  IO.println (← IO.ofExcept (inspect altered "Altered")).compress
  for (name, ss) in batches do
    IO.println (← IO.ofExcept (whole ss name)).compress
