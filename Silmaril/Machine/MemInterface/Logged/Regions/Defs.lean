module

public import Silmaril.Machine.MemInterface.Logged.Defs
public import Silmaril.Machine.Block.Paths.Defs

/-! # Resumable instruction paths and first exits -/

@[expose] public section

namespace Silmaril.Machine.MemInterface.Logged.Regions

open V2.Free Block

variable {I : Interface} {Y S A L Op T B R Tid M : Type}

/-- All typed branches, with no assumption about which replies a handler enables. -/
inductive Branch : FreeI I Y → List (Exchange I) → Y → Prop
  | ret (y) : Branch (.ret y) [] y
  | reply {c k r es y} : Branch (k r) es y → Branch (.request c k) (⟨c, r⟩ :: es) y

abbrev Tree (I : Interface) (S T : Type) := FreeI I (Paths.Outcome S T)

/-- Only normal retirement resumes. A terminal payload can carry the local state. -/
def resume (p : Tree I S T) (next : S → Tree I S T) : Tree I S T :=
  FreeI.bind p fun
    | .ok t => next t
    | .error k => .ret (.error k)

/-- Local registers and concrete PC live in S. Shared state belongs to the handler. -/
structure Program (I : Interface) (S A L Op T : Type) where
  pc : S → A
  label : A → L
  advance : A → Nat → A
  image : A → Option (Op × Nat)
  instr : Op → Nat → S → Tree I S T

namespace Program

variable (P : Program I S A L Op T)

/-- Instantiate the existing path certificates over *every* branch of the instruction. -/
def isa : Paths.ISA S A L Op (Exchange I) T :=
  ⟨P.pc, P.label, P.advance, P.image, fun i n s => Branch (P.instr i n s)⟩

/-- Attach the suffix under each request. No handler is run during composition. -/
def code (next : S → Tree I S T) : List (Paths.Occurrence L Op) → S → Tree I S T
  | [], s => next s
  | o :: rest, s => resume (P.instr o.inst o.bytes s) (code next rest)

variable (src : B → Paths.Source L Op) (g : Paths.Region S L B) [DecidablePred g.support]

/-- Count blocks. The outside check precedes the fuel check, including at zero. -/
def routed (cutoff : S → Paths.Terminal T) (n : Nat) (s : S) : Tree I S T :=
  if g.support (P.isa.here s) then
    match n with
    | 0 => .ret (.error (cutoff s))
    | k + 1 => P.code (routed cutoff k) (src (g.route (P.isa.here s))).code s
  else .ret (.ok s)

/-- Count instructions, looking up the actual PC and checking support at every start.
Neither the source table nor the block routing function is consulted. -/
def dispatch (cutoff : S → Paths.Terminal T) (n : Nat) (s : S) : Tree I S T :=
  if g.support (P.isa.here s) then
    match n, P.image (P.pc s) with
    | k + 1, some (i, bytes) => resume (P.instr i bytes s) (dispatch cutoff k)
    | _, _ => .ret (.error (cutoff s))
  else .ret (.ok s)

/-- Only blocks selected at admitted entries need a common width bound. -/
def Bounded (width : Nat) : Prop :=
  ∀ s, g.admit s → (src (g.route (P.isa.here s))).code.length ≤ width

end Program

/-- Each thread selects a RegionId, whose route selects a BlockId in a shared image. -/
structure Entries (S L B R Tid : Type) where
  regions : R → Paths.Region S L B
  id : Tid → R
  start : Tid → S

namespace Entries

variable (e : Entries S L B R Tid) (P : Program I S A L Op T) (src : B → Paths.Source L Op)

def region (t : Tid) := e.regions (e.id t)

def budget (t : Tid) := (e.region t).rank (P.isa.here (e.start t)) + 1

def Certified (width : Nat) : Prop :=
  ∀ t, (e.region t).admit (e.start t) ∧
    P.isa.Wired src (e.region t) ∧ P.Bounded src (e.region t) width

variable [∀ t, DecidablePred (e.region t).support]

def routed (cutoff : S → Paths.Terminal T) (t : Tid) :=
  P.routed src (e.region t) cutoff (e.budget P t) (e.start t)

def dispatch (cutoff : S → Paths.Terminal T) (width : Nat) (t : Tid) :=
  P.dispatch (e.region t) cutoff (e.budget P t * width) (e.start t)

end Entries

/-- Extract one thread's ordered exchanges from a schedule. -/
def localLog [DecidableEq Tid] (t : Tid) (es : List (Tid × Exchange I)) :=
  es.filterMap fun e => if e.1 = t then some e.2 else none

/-- Allow independent handler transitions, including after all threads return.
A silent transition leaves every continuation unchanged. -/
inductive WithSilent [DecidableEq Tid] (H : Interleaving.Handler I Tid M) (silent : M → M → Prop) :
    ((Tid → FreeI I Y) × M) → List (Tid × Exchange I) → ((Tid → FreeI I Y) × M) → Prop
  | request {x es y} : Interleaving.Step H x es y → WithSilent H silent x es y
  | internal {ps m m'} : silent m m' → WithSilent H silent (ps, m) [] (ps, m')

end Silmaril.Machine.MemInterface.Logged.Regions
