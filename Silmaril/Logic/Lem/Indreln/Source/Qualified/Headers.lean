module

public import Silmaril.Logic.Lem.Indreln.Source.Sized.Headers
public import Silmaril.Logic.Lem.Indreln.Source.Positive.Defs
public import Silmaril.Logic.Lem.Numeric.Class.Qualified.Signature

/-! # Ordered class predicates on a simultaneous Lem relation signature -/

@[expose] public section
namespace Silmaril.Logic.Lem.Indreln.Source.Qualified

open Numeric.Class (Need)
open Numeric.Class.Qualified (Lookup Constraints)
open Elaboration (Check Namespace reject)

variable {s : Numeric.Source.Signature}

/-- A requirement mentions only parameters. Members can have different
plain arguments while sharing all the type, size and dictionary inputs. -/
abbrev withBody (s : Numeric.Source.Signature) (t : s.params.Ty) : Numeric.Source.Signature :=
  ⟨s.params, s.scheme.ranges, t⟩

def reindex (t : s.params.Ty) : Need s → Need (withBody s t)
  | .ordinary r => .ordinary r
  | .length k i d => .length k i d

theorem reindex_dict (t : s.params.Ty) (x : Need s) : (reindex t x).dict = x.dict := by cases x <;> rfl

theorem reindex_constraints {get src ds} (h : Constraints get s src ds) (t : s.params.Ty) :
    Constraints get (withBody s t) src (ds.map (reindex t)) := by
  induction h with
  | nil => exact .nil
  | cons a b c _ ih => exact .cons a b c ih
  | ordinary a b c _ ih => exact .ordinary a b c ih

structure Headers (ns : Namespace) (get : Lookup) (ms : List Surface.Relation) where
  base : Numeric.Source.Signature
  needs : List (Need base)
  required : needs ≠ []
  distinct : (needs.map Need.key).Nodup
  args : Fin ms.length → List base.params.Ty
  typed : ∀ i, Numeric.Source.SpecifiesIn ns (Classes.Source.withoutClasses (ms.get i).scheme)
    (withBody base (Sized.predicate (args i)))
  classes : ∀ i, Constraints get base (Classes.Source.predicates (ms.get i).scheme) needs
  predicates : generates ms = false

namespace Headers
variable {ns : Namespace} {get : Lookup} {ms : List Surface.Relation} (b : Headers ns get ms)

abbrev params := b.base.params
abbrev Index := {ν // Numeric.Satisfies b.base.scheme.ranges ν}

def spec (i : Fin ms.length) : Numeric.Class.Qualified :=
  let t := Sized.predicate (b.args i)
  ⟨withBody b.base t, b.needs.map (reindex t)⟩

theorem constraints (i : Fin ms.length) :
    Constraints get (b.spec i).plain (Classes.Source.predicates (ms.get i).scheme) (b.spec i).needs :=
  reindex_constraints (b.classes i) _

theorem admits_iff (i : Fin ms.length) (ν : Numeric.Assignment b.params.sizes.length) :
    Numeric.Satisfies b.base.scheme.ranges ν ↔ ∀ r ∈ ((ms.get i).scheme.quant.getD ⟨[], [], []⟩).ranges,
      Numeric.Source.rangeHolds (Numeric.Source.Meaning.named b.params.sizes ν) r := by
  have eq := Numeric.Source.Meaning.admits_iff (b.typed i) ν
  cases h : (ms.get i).scheme.quant <;> simpa only [Classes.Source.withoutClasses, h, Option.map_none, Option.map_some, Option.getD_some, params] using eq

def sig (v : b.Index) : Signature b.params.types.length ms.length := fun i => Sized.telescope (b.args i) v.val

def annotation (v : b.Index) (e : Surface.TypeNode) (a : Core.Ty b.params.types.length) : Prop :=
  ∃ t, Numeric.Source.TypeIn ns b.params e t ∧ t.erase v.val = a

def inputs (v : b.Index) : Positive.Inputs b.params.types.length :=
  ⟨⟨b.needs.length, fun i => (b.needs.get i).dict.erase v.val⟩, fun i => (b.needs.get i).name⟩

private theorem erase (t : s.params.Ty) (ν : Numeric.Assignment s.params.sizes.length) (ds : List (Need s)) :
    (Numeric.Class.Qualified.arrows (ds.map (reindex t)) t).erase ν =
      Core.Ty.arrows (fun i => (ds.get i).dict.erase ν) (t.erase ν) := by
  induction ds with
  | nil => rfl
  | cons a _ ih => exact congrArg₂ Core.Ty.arr (congrArg (·.erase ν) (reindex_dict t a)) ih

theorem specializes (v : b.Index) (i : Fin ms.length) :
    (b.spec i).lower.scheme.body.erase v.val = Core.Ty.arrows (b.inputs v).tel.types (predicateTypes (b.sig v) i) :=
  (erase (Sized.predicate (b.args i)) v.val b.needs).trans (congrArg (Core.Ty.arrows _) (Sized.erase_predicate (b.args i) v.val))

end Headers

/-- All members must explicitly agree on the ordered nominal requirements.
Printed or inferred constraints cannot discharge this check. -/
def headers (ns : Namespace) (get : Lookup) (ms : List Surface.Relation) (fuel := 256) :
    Check (Headers ns get ms) := do
  let some m := ms.head? | reject default "empty relation group"
  let ⟨b, _⟩ ← Numeric.Source.signatureIn ns fuel (Classes.Source.withoutClasses m.scheme)
  let ⟨ds, _⟩ ← Numeric.Class.Qualified.readNeeds get b (Classes.Source.predicates m.scheme)
  if valid : ds ≠ [] ∧ (ds.map Need.key).Nodup ∧ generates ms = false then
    let read (i : Fin ms.length) : Check {xs : List b.params.Ty //
        Numeric.Source.SpecifiesIn ns (Classes.Source.withoutClasses (ms.get i).scheme)
          (withBody b (Sized.predicate xs)) ∧ Constraints get b (Classes.Source.predicates (ms.get i).scheme) ds} := do
      let r := ms.get i
      let ⟨sig, h⟩ ← Numeric.Source.signatureIn ns fuel (Classes.Source.withoutClasses r.scheme)
      let ⟨es, hc⟩ ← Numeric.Class.Qualified.readNeeds get b (Classes.Source.predicates r.scheme)
      if hp : sig.params = b.params then
        let xs := Sized.domains (hp ▸ sig.scheme.body : b.params.Ty)
        if eq : sig = withBody b (Sized.predicate xs) ∧ es = ds then return ⟨xs, eq.1 ▸ h, eq.2 ▸ hc⟩
        else reject r.name.span "different relation constraints or non-Boolean result"
      else reject r.name.span "different relation parameters"
    let xs ← Elaboration.gather read
    return ⟨b, ds, valid.1, valid.2.1, fun i => (xs i).val, fun i => (xs i).property.1,
      fun i => (xs i).property.2, valid.2.2⟩
  else reject m.name.span "expected distinct class requirements and no generation requests"

end Silmaril.Logic.Lem.Indreln.Source.Qualified
