module

public import Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.Installed.Thms

/-! Sorted interpretation of the Event, clock and PNVI fragment of the
printed queue. Reification uses only the declared signature and lexical
scope. Truth is checked separately, after elaboration. -/

@[expose] public section
namespace Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.Installed.Queue
open Silmaril.Logic.Smt SameLoc PostPopVC.Body1

inductive Ty where
  | bool | int | event | kind | order | addr | ptr
  deriving DecidableEq

inductive Action where
  | load | store | rmw | fence | kill | memop
  deriving DecidableEq

abbrev Ty.Val : Ty → Type
  | .bool => Bool
  | .int => Int
  | .event => Event
  | .kind => Action
  | .order => Fin 16
  | .addr => Address
  | .ptr => Pointer Address

def Ty.equal : (t : Ty) → t.Val → t.Val → Bool
  | .bool, x, y => x == y
  | .int, x, y => x == y
  | .event, x, y => x == y
  | .kind, x, y => x == y
  | .order, x, y => x == y
  | .addr, x, y => x == y
  | .ptr, .allocated p x, .allocated q y => p == q && x == y
  | .ptr, .null, .null | .ptr, .fn, .fn => true
  | .ptr, _, _ => false

structure Extension where
  pnvi : Completion
  sc : Event → Int

def chosen : Extension := ⟨satisfying,fun _ => 0⟩

/-- Calls close over the resolved definition, never an assumed application
result. Formal arguments have a fresh frame. Lets are substituted while
checking, with their original syntax retained in the occurrence table. -/
inductive Term : Ty → Type where
  | lit {s : Ty} (v : s.Val) : Term s
  | first : Term .event
  | second : Term .event
  | sc : Term .int
  | call₀ {s} (body : Term s) : Term s
  | call₁ {s} (body : Term s) (x : Term .event) : Term s
  | call₂ {s} (body : Term s) (x y : Term .event) : Term s
  | eq {s} (a b : Term s) : Term .bool
  | ite {s} (p : Term .bool) (a b : Term s) : Term s
  | conj (p q : Term .bool) : Term .bool
  | disj (p q : Term .bool) : Term .bool
  | neg (p : Term .bool) : Term .bool
  | lt (x y : Term .int) : Term .bool
  | le (x y : Term .int) : Term .bool
  | minus (x : Term .int) : Term .int
  | add (x y : Term .int) : Term .int
  | mul (x y : Term .int) : Term .int
  | addr (i : Term .int) : Term .addr
  | ptr (p : Term .int) (a : Term .addr) : Term .ptr
  | index (a : Term .addr) : Term .int
  | get (p : Term .ptr) : Term .addr

def Term.eval (c : Extension) (x y : Event) : {s : Ty} → Term s → s.Val
  | _, .lit v => v
  | _, .first => x
  | _, .second => y
  | _, .sc => c.sc x
  | _, .call₀ f => f.eval c .e0 .e0
  | _, .call₁ f a => f.eval c (a.eval c x y) .e0
  | _, .call₂ f a b => f.eval c (a.eval c x y) (b.eval c x y)
  | _, .eq (s := s) a b => s.equal (a.eval c x y) (b.eval c x y)
  | _, .ite p a b => if p.eval c x y then a.eval c x y else b.eval c x y
  | _, .conj p q => p.eval c x y && q.eval c x y
  | _, .disj p q => p.eval c x y || q.eval c x y
  | _, .neg p => !(p.eval c x y)
  | _, .lt a b => decide (a.eval c x y < b.eval c x y)
  | _, .le a b => decide (a.eval c x y ≤ b.eval c x y)
  | _, .minus a => -(a.eval c x y)
  | _, .add a b => a.eval c x y + b.eval c x y
  | _, .mul a b => a.eval c x y * b.eval c x y
  | _, .addr i => ⟨i.eval c x y⟩
  | _, .ptr p a => .allocated (p.eval c x y) (a.eval c x y)
  | _, .index a => (a.eval c x y).index
  | _, .get p => c.pnvi.getAddr (p.eval c x y)

abbrev Packed := (s : Ty) × Term s

def expect (s : Ty) (a : Packed) : Option (Term s) :=
  if h : a.1 = s then some (h ▸ a.2) else none

inductive Arity where
  | zero | one | two
  deriving DecidableEq

structure Binding where
  arity : Arity
  body : Packed

abbrev Table := List (String × Binding)
abbrev Locals := List (String × Packed)

def Binding.call (f : Binding) (args : List Packed) : Option Packed := do
  let ⟨s,b⟩ := f.body
  match f.arity, args with
  | .zero, [] => return ⟨s,.call₀ b⟩
  | .one, [x] => return ⟨s,.call₁ b (← expect .event x)⟩
  | .two, [x,y] => return ⟨s,.call₂ b (← expect .event x) (← expect .event y)⟩
  | _, _ => none

def applyOp (fs : Table) (name : String) (args : List Packed) : Option Packed := do
  match name, args with
  | "=", [⟨s,a⟩,b] => return ⟨.bool,.eq a (← expect s b)⟩
  | "ite", [p,⟨s,a⟩,b] => return ⟨s,.ite (← expect .bool p) a (← expect s b)⟩
  | "not", [p] => return ⟨.bool,.neg (← expect .bool p)⟩
  | "=>", [p,q] => return ⟨.bool,.disj (.neg (← expect .bool p)) (← expect .bool q)⟩
  | "and", a :: b :: rest | "or", a :: b :: rest =>
    let xs ← (b :: rest).mapM (expect .bool)
    return ⟨.bool,xs.foldl (if name == "and" then Term.conj else Term.disj) (← expect .bool a)⟩
  | "<", [a,b] => return ⟨.bool,.lt (← expect .int a) (← expect .int b)⟩
  | ">", [a,b] => return ⟨.bool,.lt (← expect .int b) (← expect .int a)⟩
  | "<=", [a,b] => return ⟨.bool,.le (← expect .int a) (← expect .int b)⟩
  | "-", [a] => return ⟨.int,.minus (← expect .int a)⟩
  | "+", [a,b] => return ⟨.int,.add (← expect .int a) (← expect .int b)⟩
  | "*", [a,b] => return ⟨.int,.mul (← expect .int a) (← expect .int b)⟩
  | "addr_pnvi", [i] => return ⟨.addr,.addr (← expect .int i)⟩
  | "ptr_pnvi", [p,a] => return ⟨.ptr,.ptr (← expect .int p) (← expect .addr a)⟩
  | "get_addr", [p] => return ⟨.addr,.get (← expect .ptr p)⟩
  | "get_index_pnvi", [a] => return ⟨.int,.index (← expect .addr a)⟩
  | _, [] => none
  | _, _ => (← fs.lookup name).call args

def atom (fs : Table) (env : Locals) (n : String) : Option Packed := do
  if let some x := env.lookup n then return x
  match n with
  | "true" => return ⟨.bool,.lit true⟩
  | "false" => return ⟨.bool,.lit false⟩
  | "Load" => return ⟨.kind,.lit .load⟩
  | "Store" => return ⟨.kind,.lit .store⟩
  | "RMW" => return ⟨.kind,.lit .rmw⟩
  | "NA" => return ⟨.order,.lit 0⟩
  | "null_pnvi" => return ⟨.ptr,.lit .null⟩
  | "fn_pnvi" => return ⟨.ptr,.lit .fn⟩
  | _ =>
    if let some e := event (.atom n) then return ⟨.event,.lit e⟩
    if let some f := fs.lookup n then return ← f.call []
    return ⟨.int,.lit (← numeral (.atom n))⟩

/-- Every simultaneous RHS sees the old scope. Only the printer's a!N
binder family is admitted. Ill-typed unused terms are rejected too. -/
def reify (fs : Table) (env : Locals) : Nat → SE → Option Packed
  | 0, _ => none
  | _+1, .atom n => atom fs env n
  | k+1, .list [.atom "let",.list (b :: bs),body] => do
    let locals ← (b :: bs).mapM fun binding => do
      let .list [.atom n,rhs] := binding | none
      let 'a' :: '!' :: ds := n.toList | none
      guard ((digits 10 decVal ds).isSome)
      return (n,← reify fs env k rhs)
    guard (decide (locals.map Prod.fst).Nodup)
    reify fs (locals ++ env) k body
  | k+1, .list (.atom n :: args) => do
    applyOp fs n (← args.mapM (reify fs env k))
  | _, _ => none

def formula (fs : Table) (r : SE) : Option (Term .bool) := do
  expect .bool (← reify fs [] 24 r)

def checkRoot (fs : Table) (c : Extension) (r : SE) : Bool :=
  (formula fs r).any fun e => e.eval c .e0 .e0

def TrueAt (fs : Table) (c : Extension) (r : SE) : Prop :=
  ∃ e, formula fs r = some e ∧ e.eval c .e0 .e0 = true

def sort? : String → Option Ty
  | "Bool" => some .bool
  | "Int" => some .int
  | "Event" => some .event
  | "EventType" => some .kind
  | "MemordType" => some .order
  | "Addr_PNVI" => some .addr
  | "Ptr_PNVI" => some .ptr
  | _ => none

/-- Independent signature of the printed fragment. Keep the spelling of
the quoted multiplier. No constructor or local can shadow a declaration. -/
def signature : String → Option (Arity × Ty)
  | "base_addr_1!138" => some (.zero,.addr)
  | "_501_518!79" | "?_483!71" | "_502_546!107" | "_504_558!119"
  | "_509_511!72" | "_506_570!131" => some (.zero,.ptr)
  | "_488_545!106" => some (.zero,.bool)
  | "|align_multiplier: 1!186|" => some (.zero,.int)
  | "co_clk!153" | "aid!164" | "sb_rf!184" | "tid!163" => some (.one,.int)
  | "addr!159" | "addr_max!158" => some (.one,.addr)
  | "guard!162" => some (.one,.bool)
  | "rf_inv!155" => some (.one,.event)
  | "memord!160" => some (.one,.order)
  | "etype!161" => some (.one,.kind)
  | "asw!151" | "crit!146" | "ctrl_dep!147" | "data_dep!148" | "psc!167"
  | "addr_dep!149" | "sb!183" | "same_loc!154" | "po!152" => some (.two,.bool)
  | "conflict!166" | "hbf!172" | "psc_f!168" | "fr!175" | "rs_prime!181"
  | "eco!174" | "sw_prime!179" | "hb!177" | "sw!178" | "fhb!173" | "rfstar!182"
  | "hb!145" | "race!165" | "scb!170" | "rs!180" | "mo!176" | "sb_neq_loc!171"
  | "psc_base!169" => some (.two,.bool)
  | _ => none

/-- The supported model bodies are independent. They see their own
formals, no other definition and no unprinted constant. -/
def definition (r : SE) : Option (String × Binding) := do
  let .list [.atom "define-fun",.atom n,.list args,.atom ty,b] := r | none
  let x : String × Packed := ("x!0",⟨.event,.first⟩)
  let y : String × Packed := ("x!1",⟨.event,.second⟩)
  let (arity,env) ← match args with
    | [] => some (Arity.zero,[])
    | [.list [.atom "x!0",.atom "Event"]] => some (.one,[x])
    | [.list [.atom "x!0",.atom "Event"],.list [.atom "x!1",.atom "Event"]] =>
      some (.two,[x,y])
    | _ => none
  let s ← sort? ty
  guard (decide (signature n = some (arity,s)))
  let body ← reify [] env 40 b
  return (n,⟨arity,⟨s,← expect s body⟩⟩)

def scDecl : String × Binding := ("sc!185",⟨.one,⟨.int,.sc⟩⟩)

abbrev Rows := List (Nat × SE)

def interpret (ds : Rows) : Option Table := do
  let defs ← ds.mapM fun d => definition d.2
  let fs := scDecl :: defs
  if (fs.map Prod.fst).Nodup then some fs else none

/-- Pad unused Event arguments only after checking arity. Every tuple of
the declared domain occurs as x and y vary. -/
def Arity.inputs (x y : Event) : Arity → List Packed
  | .zero => []
  | .one => [⟨.event,.lit x⟩]
  | .two => [⟨.event,.lit x⟩,⟨.event,.lit y⟩]

abbrev Value := (s : Ty) × s.Val

def invoke (fs : Table) (c : Extension) (name : String) (args : List Packed) : Option Value := do
  let ⟨s,t⟩ ← (← fs.lookup name).call args
  return ⟨s,t.eval c .e0 .e0⟩

def Binding.denote (f : Binding) (c : Extension) (x y : Event) : Value :=
  let ⟨s,b⟩ := f.body
  match f.arity with
  | .zero => ⟨s,b.eval c .e0 .e0⟩
  | .one => ⟨s,b.eval c x .e0⟩
  | .two => ⟨s,b.eval c x y⟩

def Preserves (fs : Table) (ds : Rows) : Prop :=
  ∀ d ∈ ds, ∃ n f, definition d.2 = some (n,f) ∧ fs.lookup n = some f ∧
    ∀ c x y, invoke fs c n (f.arity.inputs x y) = some (f.denote c x y)

def check (fs : Table) (c : Extension) (rs : Rows) :=
  rs.all fun r => checkRoot fs c r.2

def AllTrue (fs : Table) (c : Extension) (rs : Rows) : Prop :=
  ∀ r ∈ rs, TrueAt fs c r.2

/-- Equality of ordered occurrences, before let elimination. -/
def matchesRows (get : Nat → Option SE) (rs : Rows) : Bool :=
  rs.all fun (i,x) => decide (get i = some x)

def Attached (get : Nat → Option SE) (rs : Rows) : Prop :=
  ∀ r ∈ rs, get r.1 = some r.2

end Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.Installed.Queue
