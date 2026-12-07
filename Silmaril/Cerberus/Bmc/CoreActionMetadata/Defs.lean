module

public import Silmaril.Cerberus.Bmc.ScopedBody.Defs
public import Silmaril.Cerberus.Bmc.ConcreteRC11.Defs

@[expose] public section

namespace Silmaril.Cerberus.Bmc.CoreActionMetadata

open Core CoreAdapter Preexec PreexecCat ConcreteRC11

variable {M : MemoryModel} {a bty sym σ : Type}

/-- Translate the C tags verbatim; this is not a C memory-order legality test. -/
def orderTag : MemoryOrder → Order
  | .na => .na
  | .relaxed => .relaxed
  | .release => .release
  | .acquire => .acquire
  | .consume => .consume
  | .acqRel => .acqRel
  | .seqCst => .seqCst

def polarityTag : Core.Polarity → Preexec.Polarity
  | .pos => .pos
  | .neg => .neg

structure Entry where
  id : ActionId
  polarity : Preexec.Polarity
  form : Form
  deriving DecidableEq, Repr

def Entry.signature (e : Entry) : ActionId × Preexec.Polarity := (e.id, e.polarity)

def Entry.leaf (e : Entry) : Leaf := ⟨e.id, reprStr e.form⟩

/-- Static classification at the pinned operand-shape boundary. The load/store
C type operand is a literal and the pointer operand is a symbol. No operand,
store value, or sort is evaluated here. -/
def classify (id : ActionId) : PolarizedAction M a bty sym → Option Entry
  | .mk pol (.mk _ _ (.load (.mk _ _ (.val (.ctype _))) (.mk _ _ (.sym _)) mo)) =>
      some ⟨id, polarityTag pol, .load (orderTag mo)⟩
  | .mk pol (.mk _ _ (.store _ (.mk _ _ (.val (.ctype _))) (.mk _ _ (.sym _)) _ mo)) =>
      some ⟨id, polarityTag pol, .store (orderTag mo)⟩
  | .mk pol (.mk _ _ (.fence mo)) => some ⟨id, polarityTag pol, .fence (orderTag mo)⟩
  | _ => none

/-- Declarative static projection of the three singleton conversions. -/
inductive Classifies (id : ActionId) : PolarizedAction M a bty sym → Entry → Prop where
  | load (pol : Core.Polarity) (loc : Loc) (ann : a) (mo : MemoryOrder) (ty : Ctype) (ptr : sym)
      (atyp aptr : List Annot) (ttyp tptr : bty) :
      Classifies id (.mk pol (.mk loc ann (.load (.mk atyp ttyp (.val (.ctype ty))) (.mk aptr tptr (.sym ptr)) mo)))
        ⟨id, polarityTag pol, .load (orderTag mo)⟩
  | store (pol : Core.Polarity) (loc : Loc) (ann : a) (mo : MemoryOrder) (ty : Ctype) (ptr : sym)
      (atyp aptr : List Annot) (ttyp tptr : bty) (locking : Bool) (value : Pexpr M bty sym) :
      Classifies id (.mk pol (.mk loc ann (.store locking (.mk atyp ttyp (.val (.ctype ty)))
        (.mk aptr tptr (.sym ptr)) value mo))) ⟨id, polarityTag pol, .store (orderTag mo)⟩
  | fence (pol : Core.Polarity) (loc : Loc) (ann : a) (mo : MemoryOrder) :
      Classifies id (.mk pol (.mk loc ann (.fence mo))) ⟨id, polarityTag pol, .fence (orderTag mo)⟩

/-- Occurrence order on the scoped fragment; unsupported enclosing shapes are
rejected separately by `ScopedBody`, not admitted by this enumeration. -/
def occurrences (p : Path) (e : Expr M a bty sym) : List (Path × PolarizedAction M a bty sym) :=
  match e with
  | .mk _ (.action act) => [(p, act)]
  | .mk _ (.if_ _ l r) | .mk _ (.wseq _ l r) | .mk _ (.sseq _ l r) | .mk _ (.par [l, r]) =>
      occurrences (child p 0) l ++ occurrences (child p 1) r
  | .mk _ (.let_ _ _ b) | .mk _ (.bound b) => occurrences (child p 0) b
  | _ => []
termination_by sizeOf e

abbrev Ids := Path → Option ActionId

/-- A row is for this very occurrence, with the supplied ID and derived static
classifications. A positional relation on lists checks coverage in both directions. -/
def RowMatches (idsOf : Ids) (occ : Path × PolarizedAction M a bty sym) (row : Path × Entry) : Prop :=
  occ.1 = row.1 ∧ idsOf occ.1 = some row.2.id ∧ Classifies row.2.id occ.2 row.2

def collect (idsOf : Ids) (xs : List (Path × PolarizedAction M a bty sym)) : Option (List (Path × Entry)) :=
  xs.mapM fun (p, act) => do
    let id ← idsOf p
    let info ← classify id act
    return (p, info)

def Entries.leafAt (rows : List (Path × Entry)) (p : Path) : Option Leaf :=
  (rows.lookup p).map Entry.leaf

/-- The index order and identity/polarity of every row are checked against
all generated actions, including inactive ones. -/
structure Generated (σ : Type) where
  preexec : Preexecution σ
  rows : List (Path × Entry)
  aligned : rows.map (Entry.signature ∘ Prod.snd) = (allActions preexec).map (fun x => (x.id, x.polarity))

/-- Generate using occurrence IDs only. Return static metadata in the existing
Preexec vertex space; no thread relation or witness field is manufactured. -/
def generate (ρ : CoreGuard.Bindings Sym σ) (idsOf : Ids) (e : Expr M a BaseType Sym)
    (deps : DependencyCandidates) : Option (Generated σ) := do
  let rows ← collect idsOf (occurrences [] e)
  let p ← (ScopedBody.lowerPreexec ρ (fun path _ => Entries.leafAt rows path) e deps).toOption
  if h : rows.map (Entry.signature ∘ Prod.snd) = (allActions p).map (fun x => (x.id, x.polarity)) then
    some ⟨p, rows, h⟩
  else none

def Generated.row (g : Generated σ) (v : Vertex g.preexec) : Path × Entry :=
  have hlen : g.rows.length = (ids g.preexec).length := by
    simpa [ids] using congrArg List.length g.aligned
  g.rows[v.val]'(hlen.symm ▸ v.isLt)

def Generated.entry (g : Generated σ) (v : Vertex g.preexec) : Entry := (g.row v).2

/-- Reuse the supplied concrete witness data without deriving locations,
read-from, clocks, values, or thread tags from syntax. -/
def Generated.candidate (g : Generated σ) (thread : Vertex g.preexec → Thread)
    (sameLoc : Cat.Matrix (ids g.preexec).length) (rfInv : Vertex g.preexec → Vertex g.preexec)
    (coClock : Vertex g.preexec → Int) (value : BaseWitness.ValueFacts (ids g.preexec).length) :
    Candidate (ids g.preexec).length :=
  ⟨fun v => ⟨thread v, (g.entry v).form⟩, sameLoc, rfInv, coClock, value⟩

end Silmaril.Cerberus.Bmc.CoreActionMetadata
