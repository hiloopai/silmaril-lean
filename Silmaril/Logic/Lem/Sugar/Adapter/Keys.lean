module

public import Silmaril.Logic.Lem.Sugar.Adapter.Defs
public import Silmaril.Logic.Lem.Pattern.Linker.Keys.Check
import Silmaril.Logic.Lem.Pattern.Linker.Keys.Thms

/-! # Grouping of domains, actions and their pattern-bound locals -/

public section
namespace Silmaril.Logic.Lem.Sugar.Adapter
open Core
open Elaboration (World Namespace reject)
open Elaboration.Shape (keyAt readNode)

variable {w : World} {ns : Namespace} {ps : List String} {O : @Pattern.Observations w.types}
  (R : @Source.Config w.types O _ w.runtime ps.length) (c : Pattern.Linker.Keys.Context w ns ps)

/-- Every ambiguous new slot needs a grouping projected from this
pattern and input at the slot's actual carrier. Old names cannot
supply this evidence, even when a name is shadowed. -/
def projectBinders {p : Surface.Pattern} {g : Ty ps.length}
    (ks : Pattern.Linker.Keys.Hints w ns ps p (some g)) (xs : List String) (Γ : Ctx ps.length xs.length) :
    Elaboration.Check { δ : Elaboration.Shape.Locals Γ //
      ∀ i, i.val < xs.length - c.names.length → ¬TupleShape.clear (Γ i) →
      ∃ k, δ i = some k ∧ Pattern.Linker.Keys.Projects w ns ps p (some g) (xs.get i) k.val } :=
  let keys := ks.extend (ls := c.names) c.keys xs Γ
  if ok : ∀ i, i.val < xs.length - c.names.length → ¬TupleShape.clear (Γ i) → (keys i).isSome then
    .ok ⟨keys, by
      intro i hi amb
      obtain ⟨k, eq⟩ := Option.isSome_iff_exists.mp (ok i hi amb)
      exact ⟨k, eq, (ks.origin c.keys i hi eq).1⟩⟩
  else reject p.span "missing source projection for a grouped pattern binding"

/-- Read the preceding input, then project into the actual new slots.
Even if the result is Boolean, conflicting pattern groups are errors. -/
private def enter (input : Source.Input ps.length) (a : Ty ps.length) (l : Pattern.Locals ps.length)
    (required : Option Surface.Span) :
    Elaboration.Check (Pattern.Linker.Keys.Context w ns ps) := do
  let _ := w.types
  let _ := O
  let xs := l.map Prod.fst
  let Γ := fun i : Fin xs.length => (l.get (i.cast (List.length_map ..))).2
  let plain := {c with names := xs, ctx := Γ, keys := c.keys.forward (ls := c.names) xs Γ}
  if required.isNone && TupleShape.clear a then return plain
  let (p, item) ← match input with
    | .domain (.name _) => return plain
    | .domain (.list p e) =>
      pure (p, Pattern.Linker.Keys.element ((c.inputKey e (.list a)).map (·.val.val)))
    | .domain (.set p e) =>
      pure (p, (c.inputKey e (R.sets.type a)).bind fun k => R.sets.element? k.val.val)
    | .action m p e whole =>
      let fuel := e.span.stop.offset + 1
      let child := readNode w ns ps c.names c.ctx c.keys fuel
      let action := Elaboration.Shape.doValue w ns ps c.names c.ctx c.keys child whole fuel e.val
      pure (p, action.bind fun k => (Elaboration.Shape.payload ns m k.val.val).map Subtype.val)
  let candidate := match item with
    | some t => keyAt a t
    | none => Elaboration.Shape.recover a
  let some k := candidate | reject p.span "unknown tuple grouping on binder input"
  let ks ← Pattern.Linker.Keys.readUsing false w ns ps (c.binder R.patterns)
    (Pattern.Linker.Keys.payloads R.patterns) (p.span.stop.offset + 1) p (some k.val)
  let keys ← projectBinders c ks xs Γ
  return {plain with keys := keys.val}

private def childAtKey (key : Option (Ty ps.length)) : Source.Recur (Source.linkedChild w ns ps) :=
  Source.linkedRecur w ns ps fun xs Γ e a =>
    c.go xs Γ (c.keys.forward (ls := c.names) xs Γ) e a key

/-- Only result positions get the projected key. An input always sees
the preceding locals and must supply its own grouping. -/
def scopedChildren : Source.Scoped (Source.linkedChild w ns ps) (Pattern.Linker.Keys.Context w ns ps) where
  recur ctx := childAtKey ctx none
  result ctx := childAtKey ctx ctx.expected
  display ctx ty :=
    let _ := w.types
    let key := Elaboration.Shape.typeKeys ns ps (ty.span.stop.offset + 1) ty
    childAtKey ctx (key.bind fun k => R.sets.element? k.val)
  enter := enter R

end Silmaril.Logic.Lem.Sugar.Adapter
