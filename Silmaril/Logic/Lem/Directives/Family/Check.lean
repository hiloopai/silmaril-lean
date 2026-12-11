module

public import Silmaril.Logic.Lem.Directives.Family.Defs
public import Silmaril.Logic.Lem.Directives.Linker.Plan

/-! # Checking the actual ordinary schemes in a Lem pattern directive -/

@[expose] public section
namespace Silmaril.Logic.Lem.Directives.Family
open Core
open Elaboration (Namespace reject arguments gather)
open Reconstruction.Expression (Lookup)
open Datatype.Adapter (resultType argumentTypes)

variable {F : Fragment} {n k : Nat} (get : Lookup F) (ns : Namespace)

def checkPlain (p : Surface.Path) (key : Elaboration.Key) (s : Scheme) :
    Elaboration.Check (PLift (plain ns p key s)) :=
  if ok : plain ns p key s then .ok ⟨ok⟩
  else reject p.root.span "expected an unqualified, unambiguous ordinary scheme"

def checkConstructor (p : Surface.Path) (a : Ty n) : Elaboration.Check (Constructor get ns p a) := do
  let span := p.root.span
  let ⟨key, addr⟩ ← Linker.address ns .function p
  match found : get key with
  | none => reject span "pattern constructor has no ordinary value"
  | some ⟨s, sym⟩ => do
    let ok ← checkPlain ns p key s
    if det : ∀ i, visible (resultType s.body) i then
      let σ ← arguments ⟨s.arity, resultType s.body⟩ a span
      let op : Operation get ns p n := ⟨key, addr, ⟨s, sym, σ.val⟩, found, ok.down⟩
      let fields := (argumentTypes s.body).map (·.subst σ.val)
      if shape : op.ref.type = Ty.arrows fields.get a then
        return ⟨op, det, fields, List.length_map .., shape⟩
      else reject span "wrong constructor instance"
    else reject span "constructor parameter absent from its result"

def checkEliminator (p : Surface.Path) (l : Layout n k) : Elaboration.Check (Eliminator get ns p l) := do
  let span := p.root.span
  let ⟨key, addr⟩ ← Linker.address ns .function p
  match found : get key with
  | none => reject span "pattern eliminator has no ordinary value"
  | some ⟨s, sym⟩ => do
    let ok ← checkPlain ns p key s
    if generic : caseScheme l s then
      let ⟨σ, shape⟩ ← arguments s l.genericCase span
      return ⟨⟨key, addr, ⟨s, sym, σ⟩, found, ok.down⟩, generic, shape⟩
    else reject span "invalid case function arity or result parameter"

def optionalCase (l : Layout n k) : (e : Option Surface.Path) →
    Elaboration.Check ((p : Surface.Path) → e = some p → Eliminator get ns p l)
  | none => .ok (fun _ h => nomatch h)
  | some p => do
    let op ← checkEliminator get ns p l
    return fun _ h => Option.some.inj h ▸ op

def check (t : Surface.Target) (span : Surface.Span) : (d : Surface.DeclNode) →
    Elaboration.Check (Checked t get ns d)
  | .directive (.patternMatch ts ex id xs cs e) => do
    if active : Elaboration.selected t ts then
      let ⟨key, addr⟩ ← Linker.address ns .ty id
      match h : Linker.typeFormals xs with
      | none => reject span "length parameters need an indexed family"
      | some ps =>
        if distinct : ps.Nodup then
          let ⟨a, formed⟩ ← Elaboration.lowerTypeIn ns ps (4 * span.stop.offset + 1)
            ⟨id.root.span, Linker.appliedSource id ps⟩
          let clear ← if h : TupleShape.clear a then .ok (PLift.up h) else
            reject span "ambiguous tuple grouping in pattern type"
          let ms ← gather fun i => checkConstructor get ns (cs.get i) a
          if unique : (List.ofFn fun i => (ms i).key).Nodup then
            let ec ← optionalCase get ns (layout ex ms) e
            return ⟨ts, ex, id, xs, cs, e, rfl, active, key, addr, ps, h, distinct, a, clear.down, formed, ms, unique, ec⟩
          else reject span "repeated pattern constructor identity"
        else reject span "duplicate family parameter"
    else reject span "family is excluded from this target"
  | _ => reject span "expected a pattern_match declaration"

end Silmaril.Logic.Lem.Directives.Family
