module

public import Silmaril.Logic.Lem.Classes.Reconstruction.Declarations.Inactive
public import Silmaril.Logic.Lem.Classes.Reconstruction.Declarations.Language

/-! # Selected dictionary evidence and full written instance coverage -/

@[expose] public section
namespace Silmaril.Logic.Lem.Classes.Reconstruction.Declarations
open Core Lem.Reconstruction Lem.Reconstruction.Expression
open Elaboration (World Namespace)

variable {w : World} {ctx : Adapter.Context} {ns : Namespace} {ps : List String}
    {L : Language w}

variable {a : Source.ParsedInstance} {d : Surface.Decl} {i : Index d}
    {xs : Adapter.Fields w (retained ctx a)}

/-- A raw global may not bypass evidence selection by treating a
constrained symbol as an ordinary dictionary-taking function. -/
def plainGlobals {ls Γ e a} : Tree w.lookup ns ps (L.forms ctx ns ps) ls Γ e a → Bool
  | .global (k := k) .. => Language.plainKey ctx k
  | .form (n := n) tag cs => L.permitted tag && (List.finRange n).all fun i => plainGlobals (cs i)
  | .var .. | .bool | .nil => true
  | .paren u | .block u | .typed _ u | .binop u | .cons u | .lam _ _ u => plainGlobals u
  | .app x y | .letIn _ x y | .pair x y | .tuple x y | .list x y => plainGlobals x && plainGlobals y
  | .ite x y z => plainGlobals x && plainGlobals y && plainGlobals z

structure Active (L : Language w) (ctx : Adapter.Context) (ns : Namespace) (m : Written d a i)
    (xs : Adapter.Fields w (retained ctx a)) where
  slot : (retained ctx a).cls.Field
  same : (retained ctx a).cls.methods.get slot = a.profile.cls.methods.get m.field
  method : Method w ns a.params (Adapter.slots a.profile.spec) (X := L.forms ctx ns a.params)
    L.emit L.valid m.binding (xs slot)
  plain : plainGlobals method.operand.tree

/-- A hidden method can also type-check in the live vocabulary. This
route covers, for example, an overloaded numeral in a discarded field.
Neither alternative adds an equation to the public world. -/
inductive Omission (L : Language w) (ctx : Adapter.Context) (ns : Namespace) (m : Written d a i) where
  | privateField (x : Inactive w ctx ns m)
  | checked (omitted : Omitted ctx a m.field)
      (u : Term w.frag a.profile.spec.ctx (a.profile.cls.field a.profile.spec.plain.body m.field))
      (reading : Method w ns a.params (Adapter.slots a.profile.spec) (X := L.forms ctx ns a.params)
        L.emit L.valid m.binding u)
      (plain : plainGlobals reading.operand.tree)

theorem Omission.omitted {m : Written d a i} (x : Omission L ctx ns m) : Omitted ctx a m.field :=
  match x with | .privateField u => u.omitted | .checked h .. => h

/-- The two alternatives are disjoint by primary method name. -/
structure Field (L : Language w) (ctx : Adapter.Context) (ns : Namespace) (d : Surface.Decl)
    (a : Source.ParsedInstance) (xs : Adapter.Fields w (retained ctx a)) (i : Index d) where
  written : Written d a i
  status : Active L ctx ns written xs ⊕ Omission L ctx ns written

variable (f : Field L ctx ns d a xs i)

def Field.slot : Option (retained ctx a).cls.Field :=
  match f.status with | .inl u => some u.slot | .inr _ => none

def Field.operand : Σ c : Whole.Context, c.Tree w ns f.written.binding.body.val :=
  match f.status with
  | .inl u => ⟨u.method.operand.context, u.method.operand.tree⟩
  | .inr (.privateField u) => ⟨u.operand.context, u.operand.tree⟩
  | .inr (.checked _ _ u _) => ⟨u.operand.context, u.operand.tree⟩

def omission? (L : Language w) (ctx : Adapter.Context) (ns : Namespace)
    (go : Option (Adapter.CheckChildren w ns)) (m : Written d a i)
    (missing : Omitted ctx a m.field) (fuel : Nat) : Option (Omission L ctx ns m) := do
  if let some x := inactive? w ctx ns m missing fuel then return .privateField x
  let some go := go | none
  let q := a.profile.spec
  let .ok ⟨(u, _), _⟩ := Adapter.checkChild go ctx a.params (Adapter.slots q) (a.bodies m.field)
    q.ctx (a.profile.cls.field q.plain.body m.field) (Adapter.fieldKey ns a.profile m.field) | none
  let r ← method? (L.reader ctx ns a.params fuel) L.exposes (Adapter.slots q) m.binding u
  if plain : plainGlobals r.operand.tree then return .checked missing u r plain else none

def field? (L : Language w) (go : Option (Adapter.CheckChildren w ns)) {info : Adapter.Inventory} (h : info.Instance ns d.val a)
    (xs : Adapter.Fields w (retained info.context a)) (fuel : Nat) (i : Index d) :
    Option (Field L info.context ns d a xs i) := do
  let some m := written? h i | none
  let ctx := info.context
  let c := (retained ctx a).cls
  if missing : ∀ j : c.Field, (c.methods.get j).1 ≠ (a.profile.cls.methods.get m.field).1 then
    return ⟨m, .inr (← omission? L ctx ns go m missing fuel)⟩
  else
    let some j := c.methods.findFinIdx? (fun p => p.1 == m.name.val) | none
    if eq : c.methods.get j = a.profile.cls.methods.get m.field then
      let r ← method? (L.reader ctx ns a.params fuel) L.exposes (Adapter.slots a.profile.spec) m.binding (xs j)
      if plain : plainGlobals r.operand.tree then return ⟨m, .inl ⟨j, eq, r, plain⟩⟩ else none
    else none

/-- Check both directions. Repeated expressions are distinguished by
position. Omitted methods have no slot, even when the dictionary is empty. -/
def Complete (fs : ∀ i, Field L ctx ns d a xs i) : Prop :=
  (∀ j, ∃ i, (fs i).written.field = j) ∧
  (∀ i k, (fs i).written.field = (fs k).written.field → i = k) ∧
  (∀ j, ∃ i, (fs i).slot = some j) ∧
  (∀ i k, (fs i).slot ≠ none → (fs i).slot = (fs k).slot → i = k)

instance (fs : ∀ i, Field L ctx ns d a xs i) : Decidable (Complete fs) := by
  unfold Complete; infer_instance

def packed (w : World) (r : Classes.Profile) (xs : Adapter.Fields w r) : Body w.frag r.builder.lower :=
  abstractArgs (r.spec.domains Ty.param) (Dictionary.pack w.data xs)

variable {n l : Nat} {Γ : Ctx n l}

/-- Invert the *exact* nested pair applications, including the empty
tail. No beta reduction or comparison of runtime functions is used. -/
def unpack? (w : World) : {k : Nat} → (ts : Fin k → Ty n) → (t : Term w.frag Γ (Dictionary.type ts)) →
    Option {xs : ∀ i, Term w.frag Γ (ts i) // Dictionary.pack w.data xs = t}
  | 0, _, t => (Read.same? w (.bool true) t).map fun h => ⟨fun i => i.elim0, h.down⟩
  | _ + 1, ts, t => do
    let rest := fun i => ts i.succ
    let y ← Read.argument? (Dictionary.type rest) t
    let x ← Read.argument? (ts 0) y.fn
    let ⟨head⟩ ← Read.same? w ((Data.pair (ts 0) (Dictionary.type rest)).map w.data) x.fn
    let ⟨tail, ht⟩ ← unpack? w rest y.arg
    let xs : ∀ i, Term w.frag Γ (ts i) := Fin.cases x.arg tail
    have eq : Dictionary.pack w.data xs = t := by
      simpa only [Dictionary.pack, xs, Fin.cases_zero, Fin.cases_succ] using y.assemble (x.assemble head rfl) ht
    return ⟨xs, eq⟩

def fields? (w : World) (r : Classes.Profile) (t : Body w.frag r.builder.lower) :
    Option {xs : Adapter.Fields w r // packed w r xs = t} := do
  let ⟨u, hu⟩ ← openArgs? (r.spec.domains Ty.param) t
  let ⟨xs, h⟩ ← unpack? w (r.cls.field r.spec.plain.body) u
  return ⟨xs, (congrArg (abstractArgs (r.spec.domains Ty.param)) h).trans hu⟩

end Silmaril.Logic.Lem.Classes.Reconstruction.Declarations
