module

/-! # Source-level define, undefine and file inclusion (DWARF 4/5 §6.3) -/

@[expose] public section
namespace Silmaril.Dwarf.Macros

/-- An expanded macro event. Files are compiler source IDs, not line-table indices. -/
inductive Resolved where
  | define (line : Nat) (bytes : List UInt8)
  | undefine (line : Nat) (bytes : List UInt8)
  | enter (line id : Nat)
  | leave
  deriving DecidableEq, Repr

namespace Directives

abbrev Text := List UInt8

def letter (b : UInt8) : Bool :=
  b == 95 || (65 ≤ b && b ≤ 90) || (97 ≤ b && b ≤ 122)

def identifier : Text → Bool
  | [] => false
  | x :: xs => letter x && xs.all (fun b => letter b || (48 ≤ b && b ≤ 57))

/-- Object-like macros have no parameter list. An empty parameter list
is a zero-argument function-like macro. A final ellipsis is permitted. -/
structure Definition where
  name : Text
  params : Option (List Text)
  replacement : Text
  deriving DecidableEq, Repr

def Definition.valid (d : Definition) : Bool :=
  let args := d.params.getD []
  let named := if args.getLast? == some [46,46,46] then args.dropLast else args
  identifier d.name && named.all identifier && named.Nodup &&
    !(d.replacement.any (· ∈ [0,10,13])) &&
    !(d.replacement.head?.any (· ∈ [9,11,12,32]))

def Definition.head (d : Definition) : Text :=
  match d.params with
  | none => d.name
  | some args => d.name ++ [40] ++ List.intercalate [44] args ++ [41]

/-- Source location before the action. File inclusion records the parent
location, while the first inclusion and compiler options have no parent. -/
structure Site where
  file : Option Nat
  line : Nat
  deriving DecidableEq, Repr

inductive Action where
  | define (site : Site) (definition : Definition)
  | undefine (site : Site) (name : Text)
  | enter (site : Site) (id : Nat)
  | leave (id : Nat)
  deriving DecidableEq, Repr

/-- Strict standard spelling, or the observed Clang spelling of empty
replacements. Neither mode allows options after leaving the main file. -/
inductive Spelling where
  | standard | clangEmpty
  deriving DecidableEq, Repr

def Action.spell (a : Action) (policy : Spelling) : Resolved :=
  match a with
  | .define site d =>
    let text := if policy = .clangEmpty ∧ d.replacement = [] then d.head
      else d.head ++ [32] ++ d.replacement
    .define site.line text
  | .undefine site name => .undefine site.line name
  | .enter site id => .enter site.line id
  | .leave _ => .leave

/-- One translation-unit environment. Closing a header retains its macro
effects. The stack only determines the current source file. -/
structure State where
  stack : List Nat := []
  started : Bool := false
  lookup : Text → Option Definition := fun _ => none

def State.initial : State := {}

def State.atSite (s : State) (site : Site) : Prop :=
  s.stack.head? = site.file ∧
    ((s.started = false ∧ site.line = 0) ∨ (s.stack ≠ [] ∧ site.line > 0))

instance (s : State) (loc : Site) : Decidable (s.atSite loc) :=
  inferInstanceAs (Decidable (_ ∧ ((_ ∧ _) ∨ (_ ∧ _))))

def State.bind (s : State) (name : Text) (v : Option Definition) : State :=
  { s with lookup := fun x => if x = name then v else s.lookup x }

/-- A modeled source action, independent of encoded text and byte readers. -/
inductive Step (primary : Nat) (s : State) : Action → State → Prop where
  | define {loc d} : s.atSite loc → d.valid → Step primary s (.define loc d) (s.bind d.name (some d))
  | undefine {loc name} :
      s.atSite loc → identifier name → Step primary s (.undefine loc name) (s.bind name none)
  | enter {loc id} : s.atSite loc → (s.started = true ∨ id = primary) →
      Step primary s (.enter loc id) { s with stack := id :: s.stack, started := true }
  | leave {id tail} : s.stack = id :: tail → Step primary s (.leave id) { s with stack := tail }

def step (primary : Nat) (s : State) : Action → Option State
  | .define loc d => if s.atSite loc ∧ d.valid then some (s.bind d.name (some d)) else none
  | .undefine loc name => if s.atSite loc ∧ identifier name then some (s.bind name none) else none
  | .enter loc id =>
    if s.atSite loc ∧ (s.started = true ∨ id = primary) then
      some { s with stack := id :: s.stack, started := true }
    else none
  | .leave id =>
    if s.stack.head? = some id then some { s with stack := s.stack.tail } else none

inductive Executes (primary : Nat) : State → List Action → State → Prop where
  | nil (s) : Executes primary s [] s
  | cons {s mid t a as} : Step primary s a mid → Executes primary mid as t →
      Executes primary s (a :: as) t

/-- A write is a definition or an explicit removal. Include boundaries
are silent, even on return from a nested header. -/
def Action.write (a : Action) (name : Text) : Option (Option Definition) :=
  match a with
  | .define _ d => if name = d.name then some (some d) else none
  | .undefine _ n => if name = n then some none else none
  | _ => none

/-- The most recent write to one name. The outer option distinguishes
an untouched name from a name explicitly undefined by the script. -/
def lastWrite (name : Text) : List Action → Option (Option Definition)
  | [] => none
  | a :: rest => (lastWrite name rest).orElse (fun _ => a.write name)

/-- Exact ordering and arity of the independently supplied script, with
one completed main-file inclusion and the resulting environment. -/
def Models (policy : Spelling) (primary : Nat) (events : List Resolved)
    (script : List Action) (s : State) : Prop :=
  events = script.map (·.spell policy) ∧ Executes primary .initial script s ∧
    s.started = true ∧ s.stack = []

/-- Validate a structured preprocessor script. The returned state exposes
the surviving definitions. A malformed or mismatching script fails. -/
def check (policy : Spelling) (primary : Nat) (events : List Resolved)
    (script : List Action) : Option State := do
  if events ≠ script.map (·.spell policy) then none
  let s ← script.foldlM (step primary) .initial
  if s.started = true ∧ s.stack = [] then some s else none

end Directives
end Silmaril.Dwarf.Macros
