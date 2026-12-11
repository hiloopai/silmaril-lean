module

public import Silmaril.Logic.Lem.Indreln.Compile.Defs
public import Silmaril.Logic.Lem.Indreln.Source.Requests.Defs
public import Silmaril.Logic.Lem.Numeric.Source.Meaning.Ranges

/-! # Predicate headers with ordinary and numeric parameters -/

@[expose] public section
namespace Silmaril.Logic.Lem.Indreln.Source.Sized

open Numeric.Source (Params)
open Elaboration (Check Namespace reject)

variable {ps : Params}

def predicate (xs : List ps.Ty) : ps.Ty := xs.foldr Numeric.Ty.arr .bool

def telescope (xs : List ps.Ty) (ν : Numeric.Assignment ps.sizes.length) : Telescope ps.types.length :=
  ⟨xs.length, fun i => (xs.get i).erase ν⟩

theorem erase_predicate (xs : List ps.Ty) (ν : Numeric.Assignment ps.sizes.length) :
    (predicate xs).erase ν = Binders.predTy (telescope xs ν).types := by
  induction xs with
  | nil => rfl
  | cons x xs ih => exact congrArg (Core.Ty.arr (x.erase ν)) ih

/-- No implicit intersection of different members' ranges. At each
assignment all predicates in a group are specialized together. -/
structure Headers (ns : Namespace) (ms : List Surface.Relation) where
  params : Params
  numeric : params.sizes ≠ []
  ranges : List (Numeric.Constraint params.sizes.length)
  args : Fin ms.length → List params.Ty
  typed : ∀ i, Numeric.Source.SpecifiesIn ns (ms.get i).scheme ⟨params, ranges, predicate (args i)⟩
  predicates : generates ms = false

namespace Headers
variable {ns : Namespace} {ms : List Surface.Relation} (b : Headers ns ms)

abbrev Index := {ν // Numeric.Satisfies b.ranges ν}

def scheme (i : Fin ms.length) : Numeric.Scheme b.params.types.length b.params.sizes.length :=
  ⟨b.ranges, predicate (b.args i)⟩

def sig (v : b.Index) : Signature b.params.types.length ms.length := fun i => telescope (b.args i) v.val

def annotation (v : b.Index) (e : Surface.TypeNode) (a : Core.Ty b.params.types.length) : Prop :=
  ∃ t, Numeric.Source.TypeIn ns b.params e t ∧ t.erase v.val = a

theorem admits_iff (i : Fin ms.length) (ν : Numeric.Assignment b.params.sizes.length) :
    Numeric.Satisfies b.ranges ν ↔ ∀ r ∈ ((ms.get i).scheme.quant.getD ⟨[], [], []⟩).ranges,
      Numeric.Source.rangeHolds (Numeric.Source.Meaning.named b.params.sizes ν) r :=
  Numeric.Source.Meaning.admits_iff (b.typed i) ν

theorem specializes (v : b.Index) (i : Fin ms.length) :
    (b.scheme i).body.erase v.val = predicateTypes (b.sig v) i :=
  erase_predicate (b.args i) v.val

end Headers

def domains {n k : Nat} : Numeric.Ty n k → List (Numeric.Ty n k)
  | .arr a b => a :: domains b
  | _ => []

/-- Read a joint symbolic header. Shape, shared domain and Boolean
result are checked before choosing any particular length. -/
def headers (ns : Namespace) (ms : List Surface.Relation) (fuel := 256) : Check (Headers ns ms) := do
  let some first := ms.head? | reject default "empty relation group"
  let ⟨b, _⟩ ← Numeric.Source.signatureIn ns fuel first.scheme
  if ok : b.params.sizes ≠ [] ∧ generates ms = false then
    let read (i : Fin ms.length) : Check {xs : List b.params.Ty //
        Numeric.Source.SpecifiesIn ns (ms.get i).scheme ⟨b.params, b.scheme.ranges, predicate xs⟩} := do
      let r := ms.get i
      let ⟨sig, good⟩ ← Numeric.Source.signatureIn ns fuel r.scheme
      if hp : sig.params = b.params then
        let xs := domains (hp ▸ sig.scheme.body : b.params.Ty)
        if h : sig = ⟨b.params, b.scheme.ranges, predicate xs⟩ then return ⟨xs, h ▸ good⟩
        else reject r.name.span "expected a predicate on the common numeric domain"
      else reject r.name.span "different relation parameters"
    let ds ← Elaboration.gather read
    return ⟨b.params, ok.1, b.scheme.ranges, fun i => (ds i).val, fun i => (ds i).property, ok.2⟩
  else reject first.name.span "expected sized predicates without generation requests"

end Silmaril.Logic.Lem.Indreln.Source.Sized
