module

public import Silmaril.SSA.SeparationInstitution.MutexLogic.Thms
public import Silmaril.Logic.Separation.FirstOrder.Defs

/-! # SQLite status fields and caller-owned output parameters

New applications of concurrent separation logic inspired by Neel Krishnaswami's
λ_lab. See [the source correspondence](README.md).
-/

@[expose] public section

namespace Silmaril.SSA.SQLiteCSL

open Silmaril.Logic.Separation.FirstOrder
open SeparationInstitution

abbrev Word := BitVec 64
abbrev heap := resource Word
abbrev Fields := Store Word

/-- Exact ownership of a whole object, represented by its field map. -/
def object (h : Fields) : Set heap.carrier := {h}

def field (a : Nat) (x : Word) := object (singleton a x)

def put (h : Fields) (d : Nat) (x : Word) := Function.update h d (some x)

inductive PC where
  | read
  | write (x : Word)
  | done

/-- Read and store are separate scheduler steps. The temporary is thread-local. -/
def assign {S : Type} (d a : Nat) : Process heap S Unit where
  Control := PC
  start := .read
  exits c _ := c = .done
  fault c _ w := match c with
    | .read => w a = none
    | .write _ => w d = none
    | .done => False
  step c s w c' t v := match c, c' with
    | .read, .write x => w a = some x ∧ t = s ∧ v = w
    | .write x, .done => w d ≠ none ∧ t = s ∧ v = put w d x
    | _, _ => False

/-- Locations of the two internal fields for one valid status opcode. -/
structure Status where
  now : Nat
  peak : Nat
  distinct : now ≠ peak

/-- The two output parameters can coincide. -/
structure Request where
  current : Nat
  highwater : Nat
  reset : Bool

def Status.body {S : Type} (b : Status) (r : Request) : Process heap S Unit :=
  let report := (assign r.current b.now).seq (assign r.highwater b.peak)
  if r.reset then report.seq (assign b.peak b.now) else report

def Status.state (b : Status) (n p : Word) : Fields :=
  put (singleton b.now n) b.peak p

/-- The client chooses the relation between current and peak. -/
def Status.protected (b : Status) (J : Word → Word → Prop) : Set heap.carrier :=
  {h | ∃ n p, J n p ∧ h = b.state n p}

def Request.writable (r : Request) (out : Fields) : Prop :=
  out r.current ≠ none ∧ out r.highwater ≠ none

/-- The order matters for aliased pointers. -/
def Request.result (r : Request) (out : Fields) (n p : Word) :=
  put (put out r.current n) r.highwater p

def Request.reported (r : Request) (out : Fields) (J : Word → Word → Prop) : Set heap.carrier :=
  {h | ∃ n p, J n p ∧ h = r.result out n p}

namespace Institution

open MutexLogic

/-- Assertions are named by their extensions. Program names are requests. -/
abbrev signature : Signature vocabulary := ⟨⟨Set heap.carrier⟩, Request⟩

def model (b : Status) : Model semantics signature := ⟨heap, id, b.body⟩

def call (r : Request) : Term signature := critical (.name r)

def contract (b : Status) (J : Word → Word → Prop) (r : Request) (out : Fields) :
    Sentence signature :=
  judgment (bank (.atom (b.protected J))) (.atom (object out)) (call r)
    (.atom (r.reported out J))

end Institution
end Silmaril.SSA.SQLiteCSL
