module

public import Silmaril.Logic.Lem.Shallow.Sized.Defs
public import Silmaril.Logic.Lem.Pattern.Partial.Linked.Defs
import all Silmaril.Logic.Lem.Shallow.Standard

/-! # Checking claim files against an existing Standard development -/

@[expose] public section
namespace Silmaril.Logic.Lem.Shallow.Sized
open Elaboration

/-- Common closure for all-size and range-dependent checks. A closed
matrix introduces no locals, so every free head must resolve globally. -/
structure Matrix (ns : Namespace) (e : Surface.ExprNode) where
  params : Numeric.Source.Params
  locals : Domains params
  body : Surface.Expr
  closes : Closes ns e params locals body

def matrix (ns : Namespace) (fuel : Nat) (e : Surface.Expr) : Check (Matrix ns e.val) :=
  let ps := parameters e.val
  if h : ps.sizes ≠ [] ∧ ps.types.Nodup ∧ ps.sizes.Nodup then
    match head : leadingUniversal e.val with
    | none => .ok ⟨ps, [], e, ⟨.closed, rfl, h.1, h.2, fuel, rfl⟩⟩
    | some (bs, body) =>
      match names : universalNames bs with
      | none => reject e.span "restricted quantifier in a sized claim"
      | some xs =>
        if valid : xs.Nodup ∧ ∀ x ∈ xs, ns.constructorAt [x] = none then
          match ds : domains? ns ps fuel xs body.val with
          | none => reject body.span "missing ascription for quantified sized domain"
          | some ls =>
            if order : ls.map Prod.fst = xs then
              let scope := MatrixScope.universal head names valid.1 valid.2
              .ok ⟨ps, ls, body, ⟨order.symm ▸ scope, rfl, h.1, h.2, fuel, by rw [order]; exact ds⟩⟩
            else reject body.span "incorrect binder order"
        else reject e.span "duplicate or constructor name in a universal claim"
  else reject e.span "expected distinct parameters and at least one written size"

/-- Obtain the very same polymorphic symbol selected in the Standard basis. -/
def basisFull? {t r} (p : Standard.Prepared t) (inc : Component p.rules r p.types) :
    Option (@Sugar.Full p.types _ (r.basis p.types).reference) :=
  let basic := (Pattern.Partial.Linked.Image.basicPart p).trans inc
  (Standard.predicateMap p.predicates?).map (Standard.fullThrough basic.primitives)

/-- Only the primitive inclusion of the preceding world is used. -/
def lexicalFull? {r D} (w : World) (hr : w.rules = some r) (hd : w.types = D)
    (q : Option (@Sugar.Full D _ (r.basis D).reference)) : Option (@Sugar.Full w.types _ w.runtime) :=
  match D, hd, q with
  | _, rfl, q => q.map (Standard.fullThrough (w.basis r hr))

def checkBody (w : World) (ns : Namespace) (fuel : Nat) (e : Surface.Expr)
    (full? : Option (@Sugar.Full w.types _ w.runtime) := none) :
    Check (ClaimBody w ns e.val) := do
  let ⟨ps, ls, body, closes⟩ ← matrix ns fuel e
  if Numeric.Adapter.Constrained.uses ns fuel (ls.map Prod.fst) body.val then
    reject body.span "overload or unsupported syntax in a sized claim"
  let reserved := fun path => w.rules.any fun r => r.reserved ns (.ident path)
  let resolve := Numeric.Adapter.resolveGuarded w.frame ns (signature ps) reserved
  let hints : Numeric.Source.Hints (Numeric.Adapter.resolution w.frame ns (signature ps)) :=
    letI := w.types
    { full? := full?.map fun q => ⟨q.hom, q.agrees⟩ }
  let u ← Numeric.Source.synthUsing hints (Numeric.Source.identifierIn resolve) fuel ls body { result := some .bool }
  let checked ← Numeric.Source.requireType body.span .bool u
  return ⟨ps, ls, body, closes, checked⟩

def logicalDec : (k : Surface.ClaimKind) → Decidable (k ≠ .assertion)
  | .lemma | .theorem => .isTrue (by intro h; cases h)
  | .assertion => .isFalse (fun h => h rfl)

def checkJobs (w : World) (fuel : Nat) (jobs : List Job)
    (full? : Option (@Sugar.Full w.types _ w.runtime) := none) :
    Check {qs : List (Claim w) // qs.map Claim.job = jobs} :=
  match jobs with
  | [] => .ok ⟨[], rfl⟩
  | .claim k ns kind e :: rest =>
    letI := logicalDec kind
    if h : kind ≠ .assertion then do
      let u ← checkBody w ns fuel e full?
      let qs ← checkJobs w fuel rest full?
      return ⟨⟨k, ns, kind, h, e, u⟩ :: qs.val, congrArg (List.cons _) qs.property⟩
    else reject e.span "expected a lemma or theorem, not an executable assertion"
  | _ :: _ => reject default "put definitions and installations in the checked imports"

variable {t : Surface.Target} {ss more : Sources} (d : Standard.Linked t ss)

/-- Use the common layout, target selection, dependency and scope rules.
Decline name restrictions that would require inspection of an ordinary Code. -/
def checkFile (p : Parsed more) : Check (File (more := more) d) :=
  let b := d.development
  match inp : p.val with
  | [f] =>
    match named : moduleName f with
    | none => reject (origin f) "invalid Lem module filename"
    | some name =>
      if ok : b.exports.lookup name = none ∧ Ready b.exports f then
        let n := 4 * f.source.utf8ByteSize + 1
        match plan : traceLayout d.prepared.hooks.plan t (origin f) n (fileScope b.exports b.world f name) f.decls with
        | .error err => .error err
        | .ok tr =>
          if free : nameRules b.exports f tr.selected.val.2 = [] then do
            let full? := lexicalFull? b.world b.files.extension.rules_eq b.files.extension.types_eq
              (basisFull? d.prepared (.refl _))
            let qs ← checkJobs b.world n tr.selected.val.2 full?
            return ⟨f, p.property.trans (congrArg Except.ok inp), name, named, ok.1, ok.2, tr, plan, free,
              qs.val, qs.property⟩
          else reject (origin f) "unsupported name restriction"
      else reject (origin f) "duplicate module or missing import"
  | _ => reject default "expected a single sized claim file"

end Silmaril.Logic.Lem.Shallow.Sized

namespace Silmaril.Logic.Lem.Shallow

/-- Check a terminal file of all-size goals over a Standard link. -/
scoped macro "lem_sizes% " imports:term:max files:term:max : term =>
  `((success (Sized.checkFile $imports $files) (by as_aux_lemma => lem_rfl)).val)

scoped macro "lem_size_goal% " file:term:max key:term:max : term =>
  `((($file).lookup $key).get (by as_aux_lemma => lem_rfl))

end Silmaril.Logic.Lem.Shallow
