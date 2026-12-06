module

public import Silmaril.Wasm.Wax.Full.Compile.Wat.Module.Defs
public import Silmaril.Wasm.Wax.Full.Compile.Lower.HashOrder.Defs
public import Std.Data.HashMap
public import Std.Data.HashSet

/-! # Owner-run provenance and parity

Upstream stitches a module with open conditionals from the runs of its plan (`Cond_plan`):
each branch from the run that owns it, the code outside every branch from the run owning
the enclosing scope (the primary run at the top level). This module states that shape
for a combined text module and checks it against per-run reference lowerings.

A **provenance** tree runs alongside a list of text fields, one `Piece` per field:
* `leaf r`: a field lowered by run `r`, neither a conditional nor a function holding a
  statement-level conditional;
* `cond (o, ps) e`: a field-level `(@if …)`, each side's owner from the plan and its
  fields' pieces;
* `func r nodes`: a function lowered by run `r`, with a `StmtNode` per statement-level
  `(@if …)` at its top level (each side's owner and its own nested nodes);
* `hole`: a piece off a run's chosen path, not lowered by that run.

A combined output has no holes. A run's **reference** lowering types only that run's
path: every piece on it is lowered by the run, every piece off it is a hole.

`checkOwnerParity` accepts a combined output only when every piece equals the same piece
of its owner's reference, compared as rendered Wax WAT. A field-level side's fields
belong to the side's owner, and a conditional's own node to the enclosing scope's run (the
primary run at the top level). A `leaf` may not cover a conditional or a function holding
a statement conditional. A function's code outside its statement conditionals (every side
emptied) is compared against the function's run. Each statement side is compared, as its
own shell (its nested sides emptied), against its owner's reference at the same address:
each level's node ordinal and side. A hole empties a side but never removes a node at its
own level, so addresses are stable through holes. Accounting is total: an uncovered
field or node, a hole in the combined output, a hole in an owner's reference where the
owner should have lowered the piece, a missing reference, a shape mismatch, or a
difference fails, with the reason. This is a comparison policy over rendered text, not
semantic equivalence. -/

@[expose] public section

namespace Silmaril.Wasm.Wax.Full.Pipeline.Provenance

open Target Text

/-- The provenance of one side of a statement-level `(@if …)`: the run that lowered it
(`none`: a hole) and the `(@if …)` nodes directly in its content. -/
inductive StmtNode where
  | node (then_ : Option Nat × List StmtNode) (else_ : Option (Option Nat × List StmtNode))
  deriving Inhabited, Repr, BEq

/-- The provenance of one text field. -/
inductive Piece where
  /-- A field lowered by `run`: not a conditional, and not a function holding a
  statement-level conditional (those need `cond` and `func`). -/
  | leaf (run : Nat)
  /-- A function lowered by `run`, with the provenance of the statement-level `(@if …)`
  nodes at its top level (in order; nested ones inside their sides). -/
  | func (run : Nat) (nodes : List StmtNode)
  /-- A field-level `(@if …)`: each side's owner (`none`: a hole), from the plan, and its
  fields' pieces. -/
  | cond (then_ : Option Nat × List Piece) (else_ : Option (Option Nat × List Piece))
  | hole
  deriving Inhabited, Repr, BEq

/-- The owners a provenance records, in a canonical order: for each conditional (field
level or statement level), its then-side owner, the owners inside it, then its else-side
owner and the owners inside that; leaves contribute nothing. Compared with the same walk
over the plan's own items (`Pipeline.planOwners`), it anchors the labels to the plan. -/
partial def ownerSequence (ps : List Piece) : List (Option Nat) :=
  ps.flatMap fun
    | .cond (o, t) e => o :: ownerSequence t ++ ((e.map fun (eo, es) => eo :: ownerSequence es).getD [])
    | .func _ nodes => stmtOwners nodes
    | _ => []
where
  stmtOwners (ns : List StmtNode) : List (Option Nat) :=
    ns.flatMap fun
      | .node (o, t) e => o :: stmtOwners t ++ ((e.map fun (eo, es) => eo :: stmtOwners es).getD [])

/-- The shape of the conditionals a provenance (or a plan) records, with their owners:
`ownerSequence` without the flattening. It keeps what the vector drops:
* `field` and `stmt`: a field-level or a statement-level conditional;
* `body`: the statement conditionals of one function body, as a group;
* nesting: a conditional's children sit inside the side holding them;
* an absent else (`none`) apart from an empty one (`some (o, [])`).

The trees name positions, not source conditionals. Two sibling conditionals of the same
shape and owners give the same tree in either order: their labels agree. Which source
conditional sits at a position is not checked here, and nothing proves it:
* a `Piece` carries no source span;
* `Lower.reorderGuardedNeeded` only detects the import reordering (`reorderGuarded`), not
  any other change of order;
* a function's `StmtNode`s are rebuilt from the plan's source items (`Lower.stmtNodes`),
  so for statement conditionals the comparison is source against source (their grouping
  per function), not evidence about the lowered output's order.

A global initializer's conditionals (a `.body 0` item) have no piece; owner-mode lowering
refuses them before any provenance is formed. -/
inductive OwnerTree where
  | field (then_ : Option Nat × List OwnerTree) (else_ : Option (Option Nat × List OwnerTree))
  | stmt (then_ : Option Nat × List OwnerTree) (else_ : Option (Option Nat × List OwnerTree))
  | body (conds : List OwnerTree)
  deriving Inhabited, Repr, BEq

/-- The owner tree of a provenance. A function without statement conditionals, a leaf
and a hole contribute nothing, as they hold no conditional. -/
partial def ownerTree (ps : List Piece) : List OwnerTree :=
  ps.flatMap fun
    | .cond (o, t) e => [.field (o, ownerTree t) (e.map fun (eo, es) => (eo, ownerTree es))]
    | .func _ [] => []
    | .func _ nodes => [.body (stmtTree nodes)]
    | _ => []
where
  stmtTree (ns : List StmtNode) : List OwnerTree :=
    ns.map fun
      | .node (o, t) e => .stmt (o, stmtTree t) (e.map fun (eo, es) => (eo, stmtTree es))

/-- A run's reference lowering: its fields and their provenance. -/
abbrev Reference := List Text.ModuleField × List Piece

/-- The statement-level `(@if …)` nodes at the top level of a sequence: inside blocks,
loops and other control, but not inside another `(@if …)`'s sides. A node's sides are
its own level. Holes empty a side's content but never remove a node at its own level, so
an address (each level's ordinal and side) is stable through holes. -/
partial def levelNodes (is : List TInstr) : List (List TInstr × Option (List TInstr)) :=
  is.flatMap go
where
  go : TInstr → List (List TInstr × Option (List TInstr))
    | .ifAnnotation _ t e => [(t, e)]
    | .block _ _ b | .loop _ _ b | .tryTable _ _ _ b => b.flatMap go
    | .if _ _ a b => a.flatMap go ++ b.flatMap go
    | .try _ _ b cs ca => b.flatMap go ++ cs.flatMap (·.2.flatMap go) ++ (ca.map (·.flatMap go)).getD []
    | .hinted _ i => go i
    | _ => []

/-- The sequence with every statement-level `(@if …)` side emptied: the shell of the
current level. -/
partial def maskBranches (is : List TInstr) : List TInstr :=
  is.map go
where
  go : TInstr → TInstr
    | .ifAnnotation c _ e => .ifAnnotation c [] (e.map fun _ => [])
    | .block l t b => .block l t (b.map go)
    | .loop l t b => .loop l t (b.map go)
    | .tryTable l t cs b => .tryTable l t cs (b.map go)
    | .if l t a b => .if l t (a.map go) (b.map go)
    | .try l t b cs ca => .try l t (b.map go) (cs.map fun (x, b) => (x, b.map go)) (ca.map (·.map go))
    | .hinted h i => .hinted h (go i)
    | i => i

/-- A field rendered as Wax WAT, the unit of comparison. -/
def render (f : Text.ModuleField) : Except String String :=
  Wat.renderModule .wax { fields := [f] }

/-- An instruction sequence rendered as Wax WAT, inside an otherwise empty function. -/
def renderSeq (is : List TInstr) : Except String String :=
  render (.func none ⟨none, none⟩ [] is [] none)

/-- The function field's body, or a shape error. -/
def body? (where_ : String) : Text.ModuleField → Except String (List TInstr)
  | .func _ _ _ b _ _ => pure b
  | _ => throw s!"{where_}: expected a function field"

/-- The side at `address` (each level's node ordinal and side) of a body with statement
provenance `nodes`: its content, its owner, and its own nodes. -/
def navigate (where_ : String) (run : Nat) (body : List TInstr) (nodes : List StmtNode)
    (address : List (Nat × Bool)) : Except String (List TInstr × Option Nat × List StmtNode) := do
  let mut cur := body
  let mut ns := nodes
  let mut own : Option Nat := none
  for (j, side) in address do
    let some (t, e) := (levelNodes cur)[j]? | throw s!"{where_}: no statement conditional {j} at this level"
    let some (.node tp ep) := ns[j]? | throw s!"{where_}: no provenance for statement conditional {j}"
    if side then
      cur := t; own := tp.1; ns := tp.2
    else
      match e, ep with
      | some e, some ep => cur := e; own := ep.1; ns := ep.2
      | _, _ => throw s!"{where_}: statement conditional {j} has no else-side"
    -- Every side on the path, ancestors included, must be one the run selected itself.
    unless own == some run do
      throw s!"{where_}: run {run}'s reference did not select the side at {(j, side)} on this path"
  return (cur, own, ns)

/-- A reference lookup: each run's fields and pieces at the current position. -/
abbrev Refs := Nat → Except String Reference

/-- The references one level down, inside the then-side (`side = true`) or the else-side
of the conditional at index `i`. A reference whose side there is a hole has no fields
and no pieces. -/
def descend (refs : Refs) (i : Nat) (side : Bool) : Refs := fun r => do
  let (fs, ps) ← refs r
  let sideName := if side then "then" else "else"
  -- The side must be one run `r` lowered itself: not a hole, not another run's.
  let own (o : Option Nat) : Except String Unit :=
    unless o == some r do
      throw s!"run {r}'s reference has a hole or another run's {sideName}-side at field {i}"
  match fs[i]?, ps[i]? with
  | some (.moduleIf _ t e), some (.cond tp ep) =>
    if side then do own tp.1; pure (t, tp.2) else
      match e, ep with
      | some e, some ep => do own ep.1; pure (e, ep.2)
      | _, _ => throw s!"run {r}'s reference has no else-side at field {i}"
  | some (.moduleIf ..), some _ => throw s!"run {r}'s reference has no conditional piece at field {i}"
  | _, _ => throw s!"run {r}'s reference has no conditional at field {i}"

/-- Check the statement-level `(@if …)` nodes of `cur` (the content at `address` of the
function at field `i`), with provenance `nodes`, each side against its owner's
reference: only the side's own shell (its nested sides emptied) is compared; the nested
sides are checked against their own owners. -/
partial def checkStmts (refs : Refs) (at_ : String) (i : Nat) (address : List (Nat × Bool))
    (cur : List TInstr) (nodes : List StmtNode) : Except String Unit := do
  let ln := levelNodes cur
  unless ln.length == nodes.length do
    throw s!"{at_}: {ln.length} statement conditionals at this level but {nodes.length} provenance nodes"
  for (((t, e), .node tp ep), j) in (ln.zip nodes).zipIdx do
    let side (content : List TInstr) (owner : Option Nat) (nested : List StmtNode) (isThen : Bool) :
        Except String Unit := do
      let addr := address ++ [(j, isThen)]
      let where_ := s!"{at_} statement {addr}"
      let some o := owner | throw s!"{where_}: a hole in the combined output"
      let (rfs, rps) ← refs o
      let (some rf, some rp) := (rfs[i]?, rps[i]?) | throw s!"{where_}: run {o}'s reference has no field here"
      let .func _ rnodes := rp | throw s!"{where_}: run {o}'s reference has no function piece here"
      let rbody ← body? where_ rf
      -- Sibling alignment: the owner's reference has the same statement conditionals at
      -- this level as the combined output, so the ordinal addresses the same node.
      let rparent ← if address.isEmpty then pure rbody else
        (·.1) <$> navigate s!"{where_} in run {o}'s reference" o rbody rnodes address
      unless (levelNodes rparent).length == ln.length do
        throw s!"{where_}: run {o}'s reference has {(levelNodes rparent).length} statement conditionals at this level, the combined output {ln.length}"
      let (rcontent, rown, _) ← navigate s!"{where_} in run {o}'s reference" o rbody rnodes addr
      unless rown == some o do throw s!"{where_}: run {o}'s reference did not lower this side itself"
      unless (← renderSeq (maskBranches content)) == (← renderSeq (maskBranches rcontent)) do
        throw s!"{where_}: differs from run {o}'s reference"
      checkStmts refs at_ i addr content nested
    side t tp.1 tp.2 true
    match e, ep with
    | some e, some ep => side e ep.1 ep.2 false
    | none, none => pure ()
    | _, _ => throw s!"{at_}: statement conditional {j}: provenance and body disagree on the else-side"

/-- Check the fields `fs` with provenance `ps` against the references. `scope` is the run
owning these fields: the primary run at the top level, a side's owner inside it. Every
piece here must belong to `scope`. -/
partial def checkFields (refs : Refs) (scope : Nat) (where_ : String) (fs : List Text.ModuleField)
    (ps : List Piece) : Except String Unit := do
  unless fs.length == ps.length do
    throw s!"{where_}: {fs.length} fields but {ps.length} pieces: provenance does not account for every field"
  for ((f, p), i) in (fs.zip ps).zipIdx do
    let at_ := s!"{where_} field {i}"
    let refField (r : Nat) : Except String (Text.ModuleField × Piece) := do
      let (rfs, rps) ← refs r
      unless rfs.length == fs.length && rps.length == fs.length do
        throw s!"{at_}: run {r}'s reference has another shape ({rfs.length} fields)"
      match rfs[i]?, rps[i]? with
      | some rf, some rp => pure (rf, rp)
      | _, _ => throw s!"{at_}: run {r}'s reference has no field here"
    let scopeOnly (r : Nat) : Except String Unit :=
      unless r == scope do
        throw s!"{at_}: attributed to run {r} inside a scope owned by run {scope}"
    match p with
    | .hole => throw s!"{at_}: a hole in the combined output"
    | .leaf r =>
      scopeOnly r
      if f matches .moduleIf .. then
        throw s!"{at_}: a leaf cannot cover a conditional; its sides need their own owners"
      if let .func _ _ _ b _ _ := f then
        unless (levelNodes b).isEmpty do
          throw s!"{at_}: a leaf cannot cover a function holding statement conditionals"
      let (rf, rp) ← refField r
      unless rp matches .leaf _ do throw s!"{at_}: run {r}'s reference did not lower this piece itself"
      if let .leaf rr := rp then
        unless rr == r do throw s!"{at_}: run {r}'s reference attributes this piece to run {rr}"
      unless (← render f) == (← render rf) do throw s!"{at_}: differs from run {r}'s reference"
    | .cond tp ep =>
      let .moduleIf c t e := f | throw s!"{at_}: provenance says a conditional, the field is not one"
      -- The conditional's own node belongs to this scope's run.
      let (rf, rp) ← refField scope
      let .moduleIf rc _ re := rf | throw s!"{at_}: run {scope}'s reference has no conditional here"
      unless rp matches .cond .. do throw s!"{at_}: run {scope}'s reference has no conditional piece here"
      unless (← render (.moduleIf c [] (e.map fun _ => []))) == (← render (.moduleIf rc [] (re.map fun _ => []))) do
        throw s!"{at_}: the condition differs from run {scope}'s reference"
      -- Each side is checked against its owner's reference, even when it is empty: the
      -- owner must have lowered that side itself, with the same number of fields.
      let sideCheck (side : Bool) (owner : Option Nat) (sfs : List Text.ModuleField) (sps : List Piece) :
          Except String Unit := do
        let name := s!"{at_} {if side then "then" else "else"}"
        let some o := owner | throw s!"{name}: a hole in the combined output"
        let (rfs, rps) ← descend refs i side o
        unless rfs.length == sfs.length && rps.length == sfs.length do
          throw s!"{name}: run {o}'s reference has another shape ({rfs.length} fields)"
        checkFields (descend refs i side) o name sfs sps
      sideCheck true tp.1 t tp.2
      match e, ep with
      | some e, some ep => sideCheck false ep.1 e ep.2
      | none, none => pure ()
      | _, _ => throw s!"{at_}: provenance and field disagree on the else-side"
    | .func r nodes =>
      scopeOnly r
      let b ← body? at_ f
      let (rf, rp) ← refField r
      let .func rr _ := rp | throw s!"{at_}: run {r}'s reference did not lower this function itself"
      unless rr == r do throw s!"{at_}: run {r}'s reference attributes the function to run {rr}"
      let rb ← body? at_ rf
      let mask (g : Text.ModuleField) (bb : List TInstr) : Text.ModuleField := match g with
        | .func id ty ls _ ex pr => .func id ty ls (maskBranches bb) ex pr
        | g => g
      unless (← render (mask f b)) == (← render (mask rf rb)) do
        throw s!"{at_}: the code outside the statement conditionals differs from run {r}'s reference"
      checkStmts refs at_ i [] b nodes

/-- **Owner-run parity**: the combined fields `fs` (provenance `ps`) against the references
(`refs r`: run `r`'s fields and provenance), the top level owned by run `0`. -/
def checkOwnerParity (refs : Nat → Option Reference) (fs : List Text.ModuleField) (ps : List Piece) :
    Except String Unit :=
  checkFields (fun r => match refs r with
    | some x => pure x
    | none => throw s!"no reference lowering for run {r}") 0 "top level" fs ps

/-! ## Generated type declarations

A **generated declaration** is a single-member top-level type field whose name starts
with `<` (`<func:f>`, `<string>`): a name Wax source cannot spell, which the lowering
synthesizes and emits after every other field (`Lower.synthesizedFields`, upstream's
`extra_types`). Upstream records one for each reference it meets anywhere in the stitched
module and emits them once, unguarded, in its hash table's order, so they belong to the
module, not to a run. The owner-run parity checks them as a set (`checkGenerated`), and
the remaining fields piece by piece, as before (`checkOwnerParity`).

The set check, for the combined output's declarations `G` and each run's reference's
declarations `Gᵣ`:
* one declaration per name in `G`;
* no conflict: a name has one definition across `G` and every `Gᵣ` (two runs giving a
  name different definitions refuse the module: one unguarded declaration cannot be right
  in both configurations);
* exact bidirectional union: `G` is the union of the `Gᵣ` (each `Gᵣ ⊆ G`, and nothing in
  `G` comes from no run);
* order: `G`'s names in the hash table's traversal order over the union
  (`Lower.HashOrder.foldOrder`), derived from the union, not from the output.

Equal definitions are only meaningful where their names resolve alike in every
configuration, and the order is only fixed by the set where no two names share a hash
bucket. Otherwise the check fails closed (`.error`: the parity is not checked, and the
isolated guard decides, as before):
* a generated declaration that is not trailing (it would shift numeric indices), or
  fields and pieces of different lengths;
* a numeric type index in any type definition or field value type of the combined output
  or a reference (production lowering writes every type index by name, `Lower.Types.index`,
  and numbers only branch labels; a numeric index could denote a generated slot, whose
  index differs between a run's reference and the union);
* a definition referring to a name not declared at the top level outside every
  conditional, or to a top-level type that itself refers to such a name, or to a name also
  declared inside a conditional (a conditional type or alias stands for different types
  per run; the front end does not reject a top-level name redeclared in a branch, so that
  is excluded here too);
* two union names in one final hash bucket (their order depends on reference order). -/

/-- A generated declaration's name and definition, if `f` is one. -/
def generated? : Text.ModuleField → Option (String × SubType TIdx String)
  | .types r => if r.size == 1 then match r[0]! with
      | (some n, st) => if n.startsWith "<" then some (n, st) else none
      | _ => none else none
  | _ => none

/-- The fields and pieces before the trailing generated declarations (with top-level
leaf pieces), and those declarations; `.error` when a generated declaration is not
trailing. -/
def splitGenerated (fs : List Text.ModuleField) (ps : List Piece) :
    Except String (List Text.ModuleField × List Piece × List (String × SubType TIdx String)) := do
  unless fs.length == ps.length do
    throw "the fields and their provenance have different lengths"
  let n := ((fs.zip ps).reverse.takeWhile fun (f, p) => (generated? f).isSome && p matches .leaf _).length
  let k := fs.length - n
  if (fs.take k).any (generated? · |>.isSome) then
    throw "a generated type declaration is not after every other field"
  pure (fs.take k, ps.take k, (fs.drop k).filterMap generated?)

/-- The type and alias names a type refers to; `none` for a numeric index. -/
def idxRefs : TIdx → List (Option String)
  | .id n => [some n]
  | .num _ => [none]

def heapRefs : HeapType TIdx → List (Option String)
  | .type i | .exact i => idxRefs i
  | _ => []

def valRefs : ValType TIdx String → List (Option String)
  | .ref r => heapRefs r.typ
  | .alias a => [some a]
  | _ => []

def fieldRefs (f : FieldType TIdx String) : List (Option String) :=
  match f.typ with
  | .value v => valRefs v
  | .packed _ => []

def subRefs (st : SubType TIdx String) : List (Option String) :=
  (match st.typ with
    | .func f => f.params.toList.flatMap (valRefs ·.2) ++ f.results.toList.flatMap valRefs
    | .struct fs => fs.toList.flatMap (fieldRefs ·.2)
    | .array f => fieldRefs f
    | .cont i => idxRefs i) ++
  (st.supertype.map idxRefs).getD [] ++ (st.descriptor.map idxRefs).getD [] ++
  (st.describes.map idxRefs).getD []

/-- The type and alias names declared in `fs` at any depth of `(@if …)`, top level
included when `top`. -/
partial def declaredNames (top : Bool) (fs : List Text.ModuleField) : List String :=
  fs.flatMap fun
    | .types r => if top then r.toList.filterMap (·.1) else []
    | .typeAlias a _ => if top then [a] else []
    | .moduleIf _ th el => declaredNames true th ++ ((el.map (declaredNames true)).getD [])
    | _ => []

/-- A top-level declaration's definition, to compare it across runs: a type's whole
recursion group, or an alias's type. -/
inductive TopDef where
  | group (r : RecType TIdx String)
  | alias (t : ValType TIdx String)
  deriving DecidableEq, Inhabited

/-- The top-level (outside every conditional) type and alias declarations of `fs`, by
name, in order, generated ones excluded. Types and aliases share one namespace. -/
def topDecls (fs : List Text.ModuleField) : List (String × TopDef) :=
  fs.flatMap fun
    | .types r => r.toList.filterMap fun (n, _) => n.bind fun n =>
        if n.startsWith "<" then none else some (n, .group r)
    | .typeAlias a t => [(a, .alias t)]
    | _ => []

/-- The top-level names (types and aliases declared outside every conditional, not
generated, declared once, not also declared inside a conditional) whose meaning is the
same in every configuration: their definitions refer only to such names, by name.
* A name declared twice at the top level is excluded: the front end does not reject a
  repeated type or alias name (upstream reports "A type named 't' is already bound"),
  and with one name for two definitions a reference is ambiguous.
* Instability is propagated with a worklist over reverse references, each name and
  reference handled once. -/
def stableNames (fs : List Text.ModuleField) : Std.HashSet String := Id.run do
  let inBranch : Std.HashSet String := Std.HashSet.ofList (declaredNames false fs)
  let decls := topDecls fs
  let mut seen : Std.HashSet String := {}
  let mut repeated : Std.HashSet String := {}
  for (n, _) in decls do
    if seen.contains n then repeated := repeated.insert n
    seen := seen.insert n
  let defs : List (String × List (Option String)) := fs.flatMap fun
    | .types r => r.toList.filterMap fun (n, st) => n.bind fun n =>
        if n.startsWith "<" || inBranch.contains n || repeated.contains n then none else some (n, subRefs st)
    | .typeAlias a t => if inBranch.contains a || repeated.contains a then [] else [(a, valRefs t)]
    | _ => []
  -- Instability propagates from the names referring to a non-candidate or by number to
  -- the names referring to them (a worklist over reverse references: linear).
  let cands : Std.HashSet String := Std.HashSet.ofList (defs.map (·.1))
  let mut users : Std.HashMap String (List String) := {}
  let mut work : List String := []
  for (n, rs) in defs do
    for r in rs do
      match r with
      | some m => if cands.contains m then users := users.insert m (n :: (users.getD m []))
                  else work := n :: work
      | none => work := n :: work
  let mut unstable : Std.HashSet String := {}
  for _ in [0:defs.length + 1] do
    match work with
    | [] => break
    | _ =>
      let mut next := []
      for n in work do
        unless unstable.contains n do
          unstable := unstable.insert n
          next := users.getD n [] ++ next
      work := next
  return Std.HashSet.ofList ((defs.map (·.1)).filter (!unstable.contains ·))

/-- Whether every stable name has the same top-level declaration (its recursion group or
alias type) in the combined output `fs` and in each reference `rfs`: the lowering
invariant behind using the combined output's names for every run. -/
def stableAcrossRuns (stable : Std.HashSet String) (fs : List Text.ModuleField)
    (rfs : List (List Text.ModuleField)) : Bool :=
  let comb := (topDecls fs).filter (stable.contains ·.1)
  rfs.all fun rf =>
    -- One index per run: each name's first declaration and how many there are.
    let index := (topDecls rf).foldl (init := (∅ : Std.HashMap String (TopDef × Nat)))
      fun m (n, d) => match m.get? n with
        | some (d0, k) => m.insert n (d0, k + 1)
        | none => m.insert n (d, 1)
    comb.all fun (n, d) => index.get? n == some (d, 1)

/-- Whether a type definition or field value type of `fs` (at any depth) uses a numeric
type index. -/
partial def numericTypeUse (fs : List Text.ModuleField) : Bool :=
  fs.any fun
    | .types r => r.toList.any fun (_, st) => (subRefs st).contains none
    | .typeAlias _ t => (valRefs t).contains none
    | .global _ g _ _ => (valRefs g.typ).contains none
    | .func _ (t, sig) locals _ _ _ =>
      (t matches some (.num _)) ||
      ((sig.map fun f => (f.params.toList.flatMap (valRefs ·.2) ++ f.results.toList.flatMap valRefs).contains none).getD false) ||
      (locals.flatMap (valRefs ·.2)).contains none
    | .table _ tt _ _ => (heapRefs tt.reftype.typ).contains none
    | .elem _ rt _ _ => (heapRefs rt.typ).contains none
    | .moduleIf _ th el => numericTypeUse th || ((el.map numericTypeUse).getD false)
    | _ => false

/-- The set check of the generated declarations (see above): `.error` where it fails
closed, else whether the combined declarations `g` match the references' `gs`. `stable`
is the stable names (`stableNames`). Linear in the declarations, through name-indexed
maps; nothing to check without generated declarations. -/
def checkGenerated (stable : Std.HashSet String) (g : List (String × SubType TIdx String))
    (gs : List (Nat × List (String × SubType TIdx String))) : Except String (Except String Unit) := do
  if g.isEmpty && gs.all (·.2.isEmpty) then return .ok ()
  -- One declaration per name in the combined output.
  let mut comb : Std.HashMap String (SubType TIdx String) := {}
  for (n, d) in g do
    if comb.contains n then return .error "a generated type is declared twice in the combined output"
    comb := comb.insert n d
  -- One definition per name across the combined output and every reference.
  let mut defs := comb
  let mut union : Std.HashSet String := {}
  for (_, rg) in gs do
    for (n, d) in rg do
      union := union.insert n
      match defs.get? n with
      | some d' => if d' != d then
          return .error s!"the generated type {n} has different definitions in different runs"
      | none => defs := defs.insert n d
  for (n, d) in defs.toList do
    unless (subRefs d).all fun | some m => stable.contains m | none => false do
      throw s!"the generated type {n} refers to a type whose meaning may differ between runs"
  -- Exact bidirectional union (names suffice: one definition per name).
  unless union.size == comb.size && g.all (union.contains ·.1) do
    return .error "the generated types differ from the union of the runs' references"
  -- The reference's order, derived from the union's names (with no two in one bucket,
  -- the fold order of a set does not depend on insertion order).
  let unames := union.toList
  if (Lower.HashOrder.buckets unames).any (·.length > 1) then
    throw "two generated types share a hash bucket, so their order depends on reference order"
  unless g.map (·.1) == Lower.HashOrder.foldOrder unames do
    return .error "the generated types are not in the reference's hash table order"
  return .ok ()

end Silmaril.Wasm.Wax.Full.Pipeline.Provenance
