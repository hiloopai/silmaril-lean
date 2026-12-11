module

public import Silmaril.Logic.Lem.Numeric.Class.Defs

/-! # Length constraints on class-qualified signatures -/

@[expose] public section
namespace Silmaril.Logic.Lem.Numeric.Class
open Elaboration (Key Namespace Check Publication reject)
variable {s : Source.Signature}

/-- Class identity and width are part of a requirement even if none of
its fields depend on the width. -/
structure Need (s : Source.Signature) where
  path : Key
  index : Fin s.params.sizes.length
  dict : s.params.Ty
  deriving DecidableEq

def Header.need (c : Header) (i : Fin s.params.sizes.length) : Need s :=
  ⟨c.path, i, (dictionary c.type).subst Fin.elim0 (fun _ => .var i)⟩

def Need.slot (a : Need s) : String × s.params.Ty :=
  ("#length-class:" ++ String.intercalate "." a.path ++ "#" ++ toString a.index.val, a.dict)

structure Qualified where
  plain : Source.Signature
  needs : List (Need plain)
  deriving DecidableEq

def Header.qualified (c : Header) (i : c.Index) : Qualified :=
  ⟨⟨⟨[], [c.parameter]⟩, c.plain i⟩, [⟨c.path, ⟨0, Nat.zero_lt_succ _⟩, dictionary c.type⟩]⟩

namespace Qualified
variable (q : Qualified)

def arrows (ds : List (Need s)) (b : s.params.Ty) := (ds.map Need.dict).foldr Ty.arr b

def lower : Source.Signature :=
  ⟨q.plain.params, q.plain.scheme.ranges, arrows q.needs q.plain.scheme.body⟩

def inputs : Elaboration.FamilyInputs := ⟨q.plain.profile, q.needs.map Need.dict⟩

theorem inputs_lower : q.inputs.lower = q.lower.profile := rfl

theorem method_inputs (c : Header) (i : c.Index) : (c.qualified i).inputs = c.inputs i := rfl

abbrev Lookup := Surface.Path → Option Header

inductive Constraints (get : Lookup) (s : Source.Signature) :
    List (Surface.Path × Surface.Param) → List (Need s) → Prop where
  | nil : Constraints get s [] []
  | cons {p x c i src ds} : get p = some c → c.inlineFlag = false → s.params.sizes.get i = x.val →
      Constraints get s src ds → Constraints get s ((p, .length x) :: src) (c.need i :: ds)

def readNeeds (get : Lookup) (s : Source.Signature) :
    (src : List (Surface.Path × Surface.Param)) → Check {ds // Constraints get s src ds}
  | [] => .ok ⟨[], .nil⟩
  | (_, .ty x) :: _ => reject x.span "mixed type-class and length-class dictionaries"
  | (p, .length x) :: rest =>
    match h : get p with
    | none => reject p.root.span "unknown length class"
    | some c =>
      if ok : c.inlineFlag = false ∧ s.params.sizes.idxOf x.val < s.params.sizes.length then do
        let ⟨_ds, hs⟩ ← readNeeds get s rest
        return ⟨_, .cons h ok.1 (List.getElem_idxOf ok.2) hs⟩
      else reject x.span "inline length class or unbound length parameter"

def Specifies (ns : Namespace) (get : Lookup) (ty : Surface.Scheme) : Prop :=
  Source.SpecifiesIn ns (Classes.Source.withoutClasses ty) q.plain ∧
  Constraints get q.plain (Classes.Source.predicates ty) q.needs ∧
  q.needs ≠ [] ∧ (q.needs.map (fun a => (a.path, a.index))).Nodup

def read (ns : Namespace) (get : Lookup) (fuel : Nat) (ty : Surface.Scheme) :
    Check {q : Qualified // q.Specifies ns get ty} := do
  let ⟨raw, hr⟩ ← Source.signatureIn ns fuel (Classes.Source.withoutClasses ty)
  let a : Source.Signature := ⟨raw.params, raw.scheme.ranges, normalize raw.scheme.body⟩
  have eq : a = raw := congrArg (fun b => Source.Signature.mk raw.params ⟨raw.scheme.ranges, b⟩) (normalize_eq _)
  have ha : Source.SpecifiesIn ns (Classes.Source.withoutClasses ty) a := eq.symm ▸ hr
  let ⟨ds, hs⟩ ← readNeeds get a (Classes.Source.predicates ty)
  if ok : ds ≠ [] ∧ (ds.map (fun d => (d.path, d.index))).Nodup then
    return ⟨⟨a, ds⟩, ha, hs, ok⟩
  else reject ty.body.span "duplicate or missing length class constraint"

def requested (ty : Surface.Scheme) : Bool :=
  (Classes.Source.predicates ty).any fun (_, v) => match v with | .length _ => true | _ => false

/-- Planning has lexical sources only. Installation reads the frozen
class in the preceding world and rechecks the entire publication. -/
def proposed (ns : Namespace) (fuel : Nat) : Lookup := fun p => do
  let xs := Elaboration.components p
  let k ← Classes.Adapter.classKey ns xs
  let origin ← ns.moduleAt xs.dropLast
  let .classDef flag _ (.length x) ms ← origin.val.symbols.sources.lookup k | none
  let owner := ((ns.moduleAt k.dropLast).map (·.val)).getD origin.val
  let fs ← (fieldsIn (ns.overlay owner) x.val fuel ms).toOption
  return ⟨k, flag, x.val, fs.val⟩

def pending (x : String) (ascii : Option String) : Publication :=
  { pendingFamily := some (x, ascii, q.lower), metadata := tags x }

end Qualified
end Silmaril.Logic.Lem.Numeric.Class
