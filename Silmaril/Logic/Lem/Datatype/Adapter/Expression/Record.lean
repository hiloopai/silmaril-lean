module

public import Silmaril.Logic.Lem.Datatype.Adapter.Policy

/-! # Check record fields, including permutations and partial updates -/

public section
namespace Silmaril.Logic.Lem.Datatype.Adapter.Runtime
open Core Elaboration
variable {P : Prepared} {w : World} {ns : Namespace} {ps ls : List String}
  {Γ : Ctx ps.length ls.length}

abbrev Lowered (w : World) (ns : Namespace) (ps : List String) (cs : List (Premise w.frag ps)) :=
  ∀ c ∈ cs, Lowers w ns ps c.locals c.ctx c.node c.type c.term.erase

theorem lowerOne {a : Ty ps.length} (e : Surface.Expr) (v : Checked w ns ps ls Γ e.val a) :
    Lowered w ns ps [premise (e, v.term)] := by
  simpa [Lowered, premise] using v.lowers

variable (C : Runtime P w) (go : Recur w ns ps) (R : Record P w.types ps.length)

/-- Older callers cannot pass source keys into nested bindings. Fail
closed if an ambiguous field would need that capability. -/
def ungrouped (go : Recur w ns ps) : RecurKeys w ns ps :=
  fun ls Γ _ e hint group =>
    if group.any (fun k => !TupleShape.clear k) then reject e.span "record field requires grouped checking"
    else go ls Γ e hint

private def input (recur : RecurKeys w ns ps) (δ : Shape.Locals Γ)
    (fs : Fields) (groups : Option (Fin fs.length → Ty ps.length))
    (base : Option (Child w.frag Γ R.branch.self)) (span : Surface.Span)
    (j : R.branch.Slot) : Check {x : Input R ns fs base j // Lowered w ns ps x.children} := do
  if h : ∀ k : Fin fs.length, fieldKey ns (fs.get k).1 ≠ some (R.key j) then
    match eq : base with
    | none => reject span s!"missing record field {repr (R.key j)}"
    | some old => return ⟨.omitted old eq h, by simp [Lowered, Input.children]⟩
  let some k := (List.finRange fs.length).find? fun i => fieldKey ns (fs.get i).1 == some (R.key j)
    | reject span "unknown record field"
  if ok : fieldKey ns (fs.get k).1 = some (R.key j) then
    let e := (fs.get k).2
    let a := R.branch.arg j
    let clear := TupleShape.clear a
    let group := if clear then none else groups.map (· k)
    if !clear && group.isNone then
      reject span "unknown or conflicting source grouping for record fields"
    let v ← requireType e.span a (← recur ls Γ δ e (some a) group)
    return ⟨.supplied k ok v.term, lowerOne e v⟩
  else reject span "record field name mismatch"

/-- A fixed field may contain a triple even when the record has no
parameters. Check supplied slots in their original lexical context. -/
def GroupedFields (δ : Shape.Locals Γ) {fs : Fields} {base : Option (Child w.frag Γ R.branch.self)}
    (xs : Inputs R ns fs base) : Prop :=
  (∀ j, (xs.slots j).position.isSome → TupleShape.clear (R.branch.arg j)) ∨
  ∃ k : TupleShape.Key R.branch.self, ∃ ks,
    Shape.Supplied w ns ps ls Γ δ (base.map Prod.fst) fs k.val ks ∧
    ∀ j i, (xs.slots j).position = some i → TupleShape.lower (ks i) = R.branch.arg j

abbrev FieldGroups (δ : Shape.Locals Γ) (base : Option Surface.Expr) (fs : Fields) :=
  {v : TupleShape.Key R.branch.self × (Fin fs.length → Ty ps.length) //
    Shape.Supplied w ns ps ls Γ δ base fs v.1.val v.2}

def checkFields (δ : Shape.Locals Γ) {fs : Fields} {base : Option (Child w.frag Γ R.branch.self)}
    (xs : Inputs R ns fs base) (span : Surface.Span)
    (groups : Option (FieldGroups (ns := ns) R δ (base.map Prod.fst) fs)) :
    Check (PLift (GroupedFields R δ xs)) := do
  if h : ∀ j, (xs.slots j).position.isSome → TupleShape.clear (R.branch.arg j) then return ⟨.inl h⟩
  let some v := groups | reject span "unknown or conflicting source grouping for record fields"
  if ok : ∀ j i, (xs.slots j).position = some i → TupleShape.lower (v.val.2 i) = R.branch.arg j then
    return ⟨.inr ⟨v.val.1, v.val.2, v.property, ok⟩⟩
  else reject span "record selector grouping disagrees with the field type"

/-- The returned assignments account for every source occurrence, with
grouping evidence and recursive lowerings in the same context. -/
def checkInputs (recur : RecurKeys w ns ps) (δ : Shape.Locals Γ) (fs : Fields)
    (base : Option (Child w.frag Γ R.branch.self)) (span : Surface.Span)
    (lower : Lowered w ns ps (base.toList.map premise)) (group : Option (Ty ps.length)) :
    Check {xs : Inputs R ns fs base // Lowered w ns ps xs.children ∧ GroupedFields R δ xs} := do
  if ne : fs ≠ [] then
    let groups := if (List.finRange _).all (fun j => TupleShape.clear (R.branch.arg j)) then none
      else Shape.readRecord w ns ps ls Γ δ (base.map Prod.fst) fs R.branch.self
        (group.bind (Shape.keyAt R.branch.self)) (Shape.readExpected w ns ps ls Γ δ (span.stop.offset + 1))
    let slots ← Source.collect (input R recur δ fs (groups.map (·.val.2)) base span)
    if ok : ((List.finRange _).filterMap fun j => (slots j).val.position).Perm (List.finRange fs.length) then
      let xs : Inputs R ns fs base := ⟨fun j => (slots j).val, ok, ne⟩
      let grouped ← checkFields R δ xs span groups
      let children : Lowered w ns ps xs.children := by
        simp only [Lowered, Inputs.children, List.forall_mem_append, List.forall_mem_flatMap]
        exact ⟨lower, fun j _ => (slots j).property⟩
      return ⟨xs, children, grouped.down⟩
    else reject span "duplicate, unknown or foreign record field"
  else reject span "empty record field list"

def assembleKeys (recur : RecurKeys w ns ps) (δ : Shape.Locals Γ) (fs : Fields)
    (base : Option (Child w.frag Γ R.branch.self)) (span : Surface.Span)
    (lower : Lowered w ns ps (base.toList.map premise)) (group : Option (Ty ps.length)) :
    Check (Checked w ns ps ls Γ (.record (base.map Prod.fst) fs) R.branch.self) := do
  let ⟨xs, h⟩ ← checkInputs R recur δ fs base span lower group
  let f := C.use R.branch
  return C.checked (xs.emit f) xs.children (Step.record (w := w.frame) (ps := ps) (ls := ls) R xs _ (xs.observe f)) h.1

def assemble (fs : Fields) (base : Option (Child w.frag Γ R.branch.self)) (span : Surface.Span)
    (lower : Lowered w ns ps (base.toList.map premise)) :
    Check (Checked w ns ps ls Γ (.record (base.map Prod.fst) fs) R.branch.self) :=
  C.assembleKeys R (ungrouped go) (.empty _) fs base span lower none

def recordAt (p : Surface.Path) (ty : Ty ps.length) :
    Check {R : Record P w.types ps.length // R.branch.self = ty} := do
  let some ⟨g, id⟩ := fieldKey ns p >>= P.lookupField C.types
    | reject p.root.span s!"unknown record field {repr (components p)}"
  let some inst := arguments? (g.law.head id.index) ty
    | reject p.root.span "field does not belong to this record type"
  let some R := record (w := w) g id.index inst.sizes inst.args
    | reject p.root.span "expected record type"
  if h : R.branch.self = ty then return ⟨R, h⟩
  else reject p.root.span "incorrect record instance"

def selectTerminal (e : Surface.Expr) (p : Surface.Path) (last : Projects.Terminal ns ls (.field e p)) :
    Check (Synth w ns ps ls Γ (.field e p)) := do
  let ⟨a, v⟩ ← go ls Γ e none
  let ⟨R, eq⟩ ← C.recordAt (ns := ns) p a
  let u : Checked w ns ps ls Γ e.val R.branch.self := eq.symm ▸ v
  let some j := (List.finRange _).find? fun j => fieldKey ns p == some (R.key j)
    | reject p.root.span "unknown record field"
  if ok : fieldKey ns p = some (R.key j) then
    let f := C.use R.branch
    let t := R.branch.get f u.term j
    let child := (e, u.term)
    return ⟨_, C.checked t [premise child]
      (Step.get (w := w.frame) (ps := ps) (ls := ls) R j child t ⟨ok, last⟩
        (fun δ ρ => R.branch.selection f δ ρ _ j)) (lowerOne e u)⟩
  else reject p.root.span "record field name mismatch"

/-- Check a single (possibly module-qualified) field. Chained selections
are split by the expression hook before checking their terminal field. -/
def selectField (e : Surface.Expr) (p : Surface.Path) :
    Check (Synth w ns ps ls Γ (.field e p)) :=
  match h : project ns ls (.field e p) with
  | some _ => reject p.root.span "expected a single record field"
  | none => C.selectTerminal go e p (Projects.terminal h)

end Silmaril.Logic.Lem.Datatype.Adapter.Runtime
