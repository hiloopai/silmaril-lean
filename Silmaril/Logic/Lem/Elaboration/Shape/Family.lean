module

public import Silmaril.Logic.Lem.Elaboration.Shape.Instance.Thms
public import Silmaril.Logic.Lem.Numeric.Adapter.Match

/-! # Recovering the visible arrow of a size-indexed family -/

@[expose] public section
namespace Silmaril.Logic.Lem.Elaboration.Shape
open Core (Ty)

def familyNotes : (policy : Option Rules) → List (NoteType policy) → Key → List FamilyInputs
  | none, _, _ => []
  | some r, notes, k => notes.filterMap fun n => do
    let (name, v) ← r.familyInputs n
    if name = k then some v else none

/-- No note means the entire scheme is visible. A qualified note must
account for the full installed profile, including both kinds of parameter. -/
structure VisibleFamily (w : World) (ns : Namespace) (ls : List String) (p : Surface.Path) where
  name : Key
  free : ls.finIdxOf? p.root.val = none
  resolves : ns.Resolves (components p) name
  family : Numeric.Family w.frag
  found : w.familyAt name = some family
  exclusive : w.lookup name = none
  inputs : FamilyInputs
  profile : inputs.lower = family.profile
  declared : familyNotes w.rules w.notes name = [inputs] ∨
    (familyNotes w.rules w.notes name = [] ∧ inputs.hidden = [])

def visibleFamily (w : World) (ns : Namespace) (ls : List String) (p : Surface.Path) :
    Option (VisibleFamily w ns ls p) :=
  if free : ls.finIdxOf? p.root.val = none then do
    let ⟨k, hk⟩ ← (ns.resolve p.root.span (components p)).toOption
    match hf : w.familyAt k, he : w.lookup k with
    | some f, none =>
      match hn : familyNotes w.rules w.notes k with
      | [] => some ⟨k, free, hk, f, hf, he, ⟨f.profile, []⟩, rfl, .inr ⟨hn, rfl⟩⟩
      | [v] =>
        if h : v.lower = f.profile then some ⟨k, free, hk, f, hf, he, v, h, .inl hn⟩ else none
      | _ => none
    | _, _ => none
  else none

inductive NameAt : Surface.ExprNode → Surface.Path → Prop where
  | ident (p) : NameAt (.ident p) p
  | paren {e p} : NameAt e.val p → NameAt (.paren e) p
  | block {e p} : NameAt e.val p → NameAt (.block e) p

def nameAt : (e : Surface.ExprNode) → Option {p // NameAt e p}
  | .ident p => some ⟨p, .ident p⟩
  | .paren t => (nameAt t.val).map fun x => ⟨x.val, .paren x.property⟩
  | .block t => (nameAt t.val).map fun x => ⟨x.val, .block x.property⟩
  | _ => none

variable {w : World} {ns : Namespace} {ls : List String} {n : Nat}

/-- All domains and the result come from one admitted instance. The
source unifier must determine the grouping without an expected key. -/
structure FamilyFit (w : World) (ns : Namespace) (ls : List String)
    (e : Surface.ExprNode) (ds : List (Ty n)) (b : Ty n) where
  path : Surface.Path
  named : NameAt e path
  view : VisibleFamily w ns ls path
  sizes : Numeric.Assignment view.inputs.plain.lengths
  admitted : Numeric.Satisfies view.inputs.plain.scheme.ranges sizes
  clear : TupleShape.clear (view.inputs.plain.scheme.body.erase sizes)
  args : Fin view.inputs.plain.arity → Ty n
  fit : Specialization (s := ⟨_, view.inputs.plain.scheme.body.erase sizes⟩)
    (TupleShape.ofClear _ clear) args ds b none

def familyFit (w : World) (ns : Namespace) (ls : List String)
    (e : Surface.ExprNode) (ds : List (Ty n)) (b : Ty n) : Option (FamilyFit w ns ls e ds b) := do
  let ⟨p, hp⟩ ← nameAt e
  let v ← visibleFamily w ns ls p
  let s := v.inputs.plain.scheme
  let ex : Numeric.Source.Expected (Numeric.Ty n 0) :=
    { args := ds.map fun a => some (Numeric.Ty.ofCore .param (TupleShape.lower a))
      result := some (Numeric.Ty.ofCore .param b) }
  let m ← (Numeric.Adapter.select s [] (Numeric.Adapter.observe s.body ex) p.root.span).toOption
  let ν := fun i => (m.sizes i).eval Fin.elim0
  let σ := fun i => (m.types i).erase Fin.elim0
  if h : TupleShape.clear (s.body.erase ν) then
    let fit ← specialize (s := ⟨_, s.body.erase ν⟩) (TupleShape.ofClear _ h) σ ds b none
    return ⟨p, hp, v, ν, m.admitted Fin.elim0 (by simp [Numeric.Satisfies]), h, σ, fit⟩
  else none

end Silmaril.Logic.Lem.Elaboration.Shape
