module

public import Silmaril.Logic.Lem.Datatype.Source.Expression.Thms
public import Silmaril.Logic.Lem.Datatype.Source.Expression.Plan
public import Silmaril.Logic.Lem.Reconstruction.Expression.Read.Thms

/-! # Propose datatype nodes against the exact term saved by the linker -/

@[expose] public section
namespace Silmaril.Logic.Lem.Datatype.Source.Expression
open Core Elaboration Adapter Reconstruction.Expression
variable {P : Prepared} {w : World} (C : Runtime P w) {ps ls : List String}
    {Γ : Ctx ps.length ls.length} {ns : Namespace} {a b : Ty ps.length}
    {e : Surface.ExprNode} {n : Nat} {qs : Fin n → Site ps}

abbrev Offer (ns : Namespace) (ls : List String) (Γ : Ctx ps.length ls.length)
    (e : Surface.ExprNode) {a : Ty ps.length} (t : Term w.frag Γ a) :=
  Read.Proposal w (X := Form P.families ns ps) (code C) (published C) ⟨ls, Γ, e, a⟩ t

def offer? (t : Term w.frag Γ a) (op : Form P.families ns ps ⟨ls, Γ, e, b⟩ qs)
    (cs : ∀ i, (qs i).Code w.frag) (ready : published C op cs) :
    Option (Offer C ns ls Γ e t) :=
  if h : a = b then by
    subst a
    exact (Read.same? w (code C op cs) t).map fun eq => ⟨n, qs, op, cs, eq.down, ready⟩
  else none

/-- The ordinary reader can also read this identifier as a global.
Request this proposal explicitly to use its independent injection law. -/
def ctor? (b : Layout P.families ps.length) (x : String)
    (exposed : Exposes w.frame (b.branch (carriers C)).law b.index b.tag x)
    (p : Surface.Path) (t : Term w.frag Γ a) : Option (Offer C ns ls Γ (.ident p) t) := do
  let some ⟨k, resolved⟩ := (ns.resolve p.root.span (components p)).toOption | none
  if free : ls.finIdxOf? p.root.val = none then
    if key : k = b.key x ∧ ctorKey ns p = some (b.key x) then
      if name : (b.group.body b.index).constructorName b.tag = some x then
        let path : ns.Resolves (components p) (b.key x) := key.1 ▸ resolved
        let op := Form.ctor (Γ := Γ) b x free path key.2 name
        return ← offer? C t op (fun i => i.elim0) exposed
  none

variable (r : Row P.families ps.length)

def get? (e : Surface.Expr) (p : Surface.Path) (last : Projects.Terminal ns ls (.field e p))
    (t : Term w.frag Γ a) : Option (Offer C ns ls Γ (.field e p) t) := do
  let some j := (List.finRange _).find? fun j => fieldKey ns p == some (r.key j) | none
  if h : fieldKey ns p = some (r.key j) then
    let some u := Read.argument? r.layout.self t | none
    return ← offer? C t (.get r j e h last) (fun _ => u.arg) trivial
  none

abbrev Actual (F : Fragment) (Γ : Ctx ps.length ls.length) := Σ a, Term F Γ a

/-- Candidate operands only. The final comparison checks the entire
constructor spine, including the selector at every omitted slot. -/
def actuals {a : Ty ps.length} (t : Term w.frag Γ a) (xs : List (Actual w.frag Γ)) :
    List (Actual w.frag Γ) :=
  match t with
  | .app f x => actuals f (⟨_, x⟩ :: xs)
  | _ => xs

def record? (fs : Fields) (base : Option Surface.Expr) (t : Term w.frag Γ a)
    (hint : Option (Term w.frag Γ r.layout.self) := none) :
    Option (Offer C ns ls Γ (.record base fs) t) := do
  let args := actuals t []
  let slots := List.finRange (r.layout.group.layout r.layout.index r.layout.tag).arity
  let some written := (Source.collect fun k : Fin fs.length => do
    let some j := slots.find? fun j => fieldKey ns (fs.get k).1 == some (r.key j)
      | reject default "unknown field"
    let some v := args[j.val]? | reject default "missing argument"
    return v).toOption | none
  let sites : Fin fs.length → Site ps := fun k => ⟨ls, Γ, (fs.get k).2.val, (written k).1⟩
  match (dependent := true) base with
  | none =>
    let writes : ∀ k, Written (qs := sites) (Γ := Γ) r fs none k := fun k =>
      ⟨_, ⟨(fs.get k).2, k, rfl⟩, rfl, (Nat.zero_add _).symm⟩
    let some xs := plan? r ns fs none (by simp) (Nat.zero_add _).symm writes | none
    offer? C t (.record r none xs) (fun k => (written k).2) trivial
  | some old =>
    let some u := hint <|> (slots.findSome? fun j => do
      guard (!fs.any fun kv => fieldKey ns kv.1 == some (r.key j))
      let z ← args[j.val]?
      return (← Read.argument? r.layout.self z.2).arg) | none
    let qs : Fin (fs.length + 1) → Site ps := Fin.cases ⟨ls, Γ, old.val, r.layout.self⟩ sites
    let prev : Operand qs ls Γ r.layout.self := ⟨old, 0, rfl⟩
    let writes : ∀ k, Written r fs (some prev) k := fun k =>
      ⟨_, ⟨(fs.get k).2, k.succ, Fin.cases_succ ..⟩, rfl, Nat.add_comm _ _⟩
    let some xs := plan? r ns fs (some prev) (by simp [prev]) (Nat.add_comm _ _) writes | none
    let cs : ∀ i, (qs i).Code w.frag := Fin.cases u (fun k => (written k).2)
    offer? C t (.record r (some prev) xs) cs trivial

/-- Recover the substitution from the operand or result type. No field
label by itself establishes that a term has this nominal type. -/
def rowAt? (P : Prepared) (key : Key) {m : Nat} (ty : Ty m) : Option (Row P.families m) := do
  let ⟨g, id⟩ ← P.field? key
  let H := g.val.schema.header
  if h : H.lengths = 0 then
    let σ ← arguments? (H.head id.index) ty
    match eq : (g.val.schema.group.body id.index).record? with
    | none => none
    | some d => return ⟨⟨g, h, id.index, d.tag, σ.args⟩, d.label, d.single, eq⟩
  none

def operandType? {a : Ty ps.length} : Term w.frag Γ a → Option (Ty ps.length)
  | .app (a := x) .. => some x
  | _ => none

/-- Try a caller-supplied layout search after lexical disambiguation.
The chosen layout and every operand must pass exact reassembly. -/
def recordsWith (ns : Namespace) (find : Key → Ty ps.length → Option (Row P.families ps.length)) :
    Read.Proposer w (X := Form P.families ns ps) (code C) (published C)
  | ⟨ls, _, e, a⟩, t =>
    match h : project ns ls e with
    | some ⟨body, split⟩ =>
      some ⟨1, _, .split ⟨default, body⟩ split, fun _ => t, rfl, trivial⟩
    | none =>
      match e with
      | .field child p => do
        let some k := fieldKey ns p | none
        let some ty := operandType? (ps := ps) (ls := ls) (w := w) t | none
        let some row := find k ty | none
        get? C row child p (Projects.terminal h) t
      | .record base fs => do
        let some (p, _) := fs.head? | none
        let some k := fieldKey ns p | none
        let some row := find k a | none
        record? C row fs base t
      | _ => none

def records (ns : Namespace) : Read.Proposer w (X := Form P.families ns ps) (code C) (published C) :=
  recordsWith C ns (fun k ty => rowAt? P k ty)

end Silmaril.Logic.Lem.Datatype.Source.Expression
