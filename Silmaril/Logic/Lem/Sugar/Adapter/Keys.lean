module

public import Silmaril.Logic.Lem.Sugar.Adapter.Defs
public import Silmaril.Logic.Lem.Pattern.Linker.Keys.Check

/-! # Grouping of domains, actions and their pattern-bound locals -/

public section
namespace Silmaril.Logic.Lem.Sugar.Adapter
open Core
open Elaboration (World Namespace reject)
open Elaboration.Shape (keyAt readNode)

variable {w : World} {ns : Namespace} {ps : List String} {O : @Pattern.Observations w.types}
  (R : @Source.Config w.types O _ w.runtime ps.length) (c : Pattern.Linker.Keys.Context w ns ps)

/-- An inline finite set has the same element agreement obligation as a
list of those original elements. An ascription must agree with them. -/
private def setKey (a : Ty ps.length) (src : Surface.Expr) : Option (Ty ps.length) :=
  letI := w.types
  letI := O
  match src with
  | ⟨s, .set es⟩ => do
    let k ← c.inputKey ⟨s, .list es⟩ (.list a)
    Pattern.Linker.Keys.element (some k.val.val)
  | ⟨_, .paren e⟩ | ⟨_, .block e⟩ => setKey a e
  | ⟨_, .typed e t⟩ => do
    let k ← setKey a e
    let written ← Elaboration.Shape.typeKeys ns ps (t.span.stop.offset + 1) t
    guard (written.val = R.sets.type k)
    return k
  | e => do
    let k ← c.inputKey e (R.sets.type a)
    R.sets.element? k.val.val
termination_by sizeOf src

/-- Read the preceding input, then project into the actual new slots.
Even if the result is Boolean, conflicting pattern groups are errors. -/
private def enter (input : Source.Input ps.length) (a : Ty ps.length) (l : Pattern.Locals ps.length) :
    Elaboration.Check (Pattern.Linker.Keys.Context w ns ps) := do
  let _ := w.types
  let _ := O
  let xs := l.map Prod.fst
  let Γ := fun i : Fin xs.length => (l.get (i.cast (List.length_map ..))).2
  let plain := {c with names := xs, ctx := Γ, keys := c.keys.forward (ls := c.names) xs Γ}
  if TupleShape.clear a then return plain
  let (p, item) ← match input with
    | .domain (.name _) => return plain
    | .domain (.list p e) =>
      pure (p, Pattern.Linker.Keys.element ((c.inputKey e (.list a)).map (·.val.val)))
    | .domain (.set p e) => pure (p, setKey R c a e)
    | .action m p e whole =>
      let fuel := e.span.stop.offset + 1
      let child := readNode w ns ps c.names c.ctx c.keys fuel
      let action := Elaboration.Shape.doValue w ns ps c.names c.ctx c.keys child whole fuel e.val
      pure (p, action.bind fun k => (Elaboration.Shape.payload ns m k.val.val).map Subtype.val)
  let some k := item.bind (keyAt a) | reject p.span "unknown tuple grouping on binder input"
  let ks ← Pattern.Linker.Keys.read w ns ps (c.binder R.patterns) (p.span.stop.offset + 1) p (some k.val)
  return {plain with keys := ks.extend (ls := c.names) c.keys xs Γ}

def scopedChildren : Source.Scoped (Source.linkedChild w ns ps) (Pattern.Linker.Keys.Context w ns ps) where
  recur ctx := Source.linkedRecur w ns ps fun xs Γ e a =>
    ctx.go xs Γ (ctx.keys.forward (ls := ctx.names) xs Γ) e a none
  enter := enter R

end Silmaril.Logic.Lem.Sugar.Adapter
