module

public import Silmaril.Logic.Lem.Library.Numbers.Emitted.Batch.Thms
public import Silmaril.Logic.Lem.Library.Numbers.Emitted.Models
public import Silmaril.Logic.Lem.Standard.VerifiedTargets.Emitted.Native.Joint.Thms

/-! # Identify numerical kernel constants by qualified name and ground type -/

@[expose] public section
namespace Silmaril.Logic.Lem.Library.Numbers.Emitted.Joint
open Core Standard.VerifiedTargets.Emitted

abbrev Symbol := Elaboration.Key × Ty 0
abbrev F := Ground.fragment (Prod.snd : Symbol → Ty 0)
abbrev V := Cartesian.V

def name (r : Ref F 0) := (Ground.op r.sym).1

/-- Forget the table of origin, keeping the name, type and entire term. -/
def qualify {α : Type} {A : α → Ty 0} (key : α → Elaboration.Key) : Hom (Ground.fragment A) F
  | _, .op x => .op (key x,A x)

def discrete (isa : Bool) : Hom Arithmetic.F F
  | _, .inl x => qualify (Arithmetic.Head.key isa) _ x
  | _, .inr x => qualify Op.key _ x

def real (isa : Bool) : Hom Reals.F F := qualify (Reals.Symbol.key isa)

def projection (isa : Bool) : Hom Native.F F := qualify (Native.Op.name isa)

/-- Missing or ambiguous entries have no value. The typing check also
protects the cast when the selected table changes. -/
def lookup {G : Fragment} (I : ImportsTable G) (M : @Model Native.D G)
    (k : Elaboration.Key) (a : Ty 0) : Option (V a) := do
  let r ← I.find k a
  if h : r.type = a then some (cast (congrArg V h) (letI := Native.D; r.eval M Fin.elim0)) else none

noncomputable def value? (isa : Bool) (k : Elaboration.Key) (a : Ty 0) : Option (V a) :=
  (lookup (Arithmetic.table isa) Arithmetic.model k a).orElse fun _ =>
    lookup (Reals.table isa) (Reals.model isa) k a

/-- The point makes the model total. Every instance in a successful
read has a value before this completion. -/
noncomputable def model (isa : Bool) : @Model Native.D F :=
  Ground.ofRead fun r => (value? isa (name r) r.type).getD (@Ty.denote _ Native.D Fin.elim0 r.type).point

inductive Reader where
  | discrete | real | projection
  deriving DecidableEq

abbrev Reader.frag : Reader → Fragment
  | .discrete => Arithmetic.F
  | .real => Reals.F
  | .projection => Native.F

def Reader.imports (isa : Bool) : (r : Reader) → ImportsTable r.frag
  | .discrete => Arithmetic.table isa
  | .real => Reals.table isa
  | .projection => Native.table isa

def Reader.place (isa : Bool) : (r : Reader) → Hom r.frag F
  | .discrete => Joint.discrete isa
  | .real => Joint.real isa
  | .projection => Joint.projection isa

noncomputable def Reader.original (isa : Bool) : (r : Reader) → @Model Native.D r.frag
  | .discrete => Arithmetic.model
  | .real => Reals.model isa
  | .projection => Native.model isa 0

structure Row where
  reader : Reader
  fields : Fields

def Row.term? (p : Row) (isa : Bool) (a : Ty 0) : Option (Closed F a) :=
  (read (p.reader.imports isa) (p.fields.take 4) a p.fields).map (Term.map (p.reader.place isa))

noncomputable def Row.value? (p : Row) (isa : Bool) (a : Ty 0) : Option (V a) :=
  letI := Native.D
  (p.term? isa a).map fun v => v.value (model isa) Fin.elim0

/-- A comparison with the named installation. It does not test truth. -/
inductive Compared {t ss} (d : Standard.Linked t ss) : Elaboration.Key → Row → Prop
  | discrete {k xs} (o : Arithmetic.Observation d k xs) : Compared d k ⟨.discrete,xs⟩
  | real {b k xs} (o : Reals.Observation d b k xs) : Compared d k ⟨.real,xs⟩
  | projection {c xs} (o : Paired d c xs) : Compared d c.key ⟨.projection,xs⟩

variable {t ss} (d : Standard.Linked t ss) (b : Reals.Inputs d)

/-- Check a source comparison without asking for the truth of either reading.
The closed row's reader is supplied by the independent native certificate. -/
def compare? (k : Elaboration.Key) : (p : Row) → Option (PLift (Compared d k p))
  | ⟨.discrete,xs⟩ => (Arithmetic.observe? d k xs).map fun o => ⟨.discrete o⟩
  | ⟨.real,xs⟩ => (Reals.observe? d b k xs).map fun o => ⟨.real o⟩
  | ⟨.projection,xs⟩ => do
    let c ← Batch.projection? k
    let some o := paired? d c.val xs | none
    return ⟨c.property ▸ Compared.projection o⟩

def compareRows : (ks : List Elaboration.Key) → (ps : List Row) → Option (PLift (List.Forall₂ (Compared d) ks ps))
  | [], [] => some ⟨.nil⟩
  | k :: ks, p :: ps => do
    let h ← compare? d b k p
    let r ← compareRows ks ps
    return ⟨.cons h.down r.down⟩
  | _, _ => none

/-- All assertions of the two modules, in order and without duplicate keys. -/
def check (ps : List Row) : Bool :=
  let ks := Batch.keys d Batch.numerical
  decide ks.Nodup && (compareRows d b ks ps).isSome

abbrev original {w} (q : Elaboration.Claim w) :=
  @Term.value _ q.origin.types _ _ q.origin.runtime q.checked.term Fin.elim0

end Silmaril.Logic.Lem.Library.Numbers.Emitted.Joint
