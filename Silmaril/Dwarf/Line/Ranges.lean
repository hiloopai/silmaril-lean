module

public import Silmaril.Dwarf.Line.Machine

/-! # The matrix as a source relation over independently supplied operations -/

@[expose] public section

namespace Silmaril.Dwarf.Line

/-- An interval and the row at its left boundary. Point flags refer to that boundary only. -/
structure Span where
  row : Row
  limit : PC
  deriving DecidableEq, Repr

/-- Half-open. Equal consecutive pointers produce an empty interval. -/
def Span.covers (s : Span) (p : PC) : Prop :=
  ¬ p.before s.row.regs.pc ∧ p.before s.limit

instance (s : Span) (p : PC) : Decidable (s.covers p) := inferInstanceAs (Decidable (_ ∧ _))

/-- Each ordinary row extends to its immediate successor, even if that is a stop. -/
def spans : List Entry → List Span
  | [] => []
  | .stop _ :: rest => spans rest
  | .row row :: rest =>
    match rest.head? with
    | none => []
    | some next => ⟨row, next.pc⟩ :: spans rest

/-- Declarative adjacency in the *original* matrix, before any filtering. -/
def Consecutive (entries : List Entry) (s : Span) : Prop :=
  ∃ before next after, entries = before ++ .row s.row :: next :: after ∧ next.pc = s.limit

/-- All covering intervals, including overlaps between sequences. -/
def lookup (entries : List Entry) (p : PC) : List Span :=
  (spans entries).filter fun s => s.covers p

/-- Point events at an operation, including rows with an empty interval. -/
def events (entries : List Entry) (p : PC) : List Row :=
  entries.filterMap fun e =>
    match e with
    | .row r => if r.regs.pc = p then some r else none
    | .stop _ => none

/-- Identity of a reported source position. The discriminator distinguishes blocks. -/
structure Source where
  file : FileKey
  line : Nat
  column : Nat
  discriminator : Nat
  deriving DecidableEq, Repr

/-- Line zero explicitly reports no source line. An absent span reports nothing at all. -/
def Row.source (r : Row) : Option Source :=
  if r.regs.line = 0 then none
  else some ⟨r.key, r.regs.line, r.regs.column, r.regs.discriminator⟩

/-- What the matrix asserts about a PC. A relation allows multiple answers. -/
def Reports (entries : List Entry) (p : PC) (src : Option Source) : Prop :=
  ∃ s, Consecutive entries s ∧ s.covers p ∧ s.row.source = src

/-- Exact agreement on an independent domain, e.g. all operations of a compiled function.
The right-hand side is supplied from the compiler's source/PC evidence. -/
def CorrectOn (entries : List Entry) (domain : PC → Prop)
    (origin : PC → Option Source → Prop) : Prop :=
  ∀ p, domain p → ∀ src, Reports entries p src ↔ origin p src

/-- Compare sets, ignoring order and multiplicity but checking both inclusions. -/
def sameSources (xs ys : List (Option Source)) : Bool :=
  xs.all (fun x => x ∈ ys) && ys.all (fun y => y ∈ xs)

/-- Executable validator for a finite independently enumerated operation domain.
An empty expected list demands a gap, [none] demands a line-zero attribution. -/
def validate (entries : List Entry) (pcs : List PC)
    (expected : PC → List (Option Source)) : Bool :=
  let intervals := spans entries
  pcs.all fun p =>
    let claims := (intervals.filter fun s => s.covers p).map (fun s => s.row.source)
    sameSources claims (expected p)

/-- When a client has independent evidence for point events, compare the
entire ordered list at each PC, including flags and empty-range rows. -/
def validateEvents (entries : List Entry) (pcs : List PC)
    (expected : PC → List Row) : Bool :=
  pcs.all fun p => decide (events entries p = expected p)

end Silmaril.Dwarf.Line
