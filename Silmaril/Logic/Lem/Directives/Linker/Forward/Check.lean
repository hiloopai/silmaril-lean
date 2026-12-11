module

public import Silmaril.Logic.Lem.Directives.Linker.Forward.Adapter
public import Silmaril.Logic.Lem.CrossTarget.Scheduled.Defs
public import Silmaril.Logic.Lem.Shallow.Defs

/-! # Discharge forward signatures against the actual ordered installations -/

@[expose] public section
namespace Silmaril.Logic.Lem.Directives.Linker.Forward
open Core Elaboration
open CrossTarget (Spine)
open CrossTarget.Scheduled (Site sites)

variable {t : Surface.Target} {ss : Sources} {w v : World}

/-- Exactly a definition and a note. In particular, there is no
primitive allocation or assertion of an equation at this site. -/
inductive Added (w : World) (k : Key) (q : Scheme) (b : Body w.frag q) : {v : World} → Extension w v → Prop
  | mk (vacant : w.lookup k = none) (note : NoteType w.rules) :
      Added w k q b ((Extension.add w k q b vacant).comp (.note (w.extend k q b) note))

def added? (k : Key) (q : Scheme) (b : Body w.frag q) :
    (f : Extension w v) → Option (PLift (Added w k q b f))
  | .comp (.add _ j s u fresh none) (.note _ note) =>
    if hk : k = j then
      if hs : q = s then do
        let ⟨h⟩ ← sameSyntaxWith w.symbolEq (hs ▸ b : Body w.frag s).erase u.erase
        return ⟨by cases hk; cases hs; cases Term.erase_injective h; exact .mk fresh note⟩
      else none
    else none
  | _ => none

abbrev Index (d : Spine t ss) := Fin (sites d.development.files).length
def site (d : Spine t ss) (i : Index d) := (sites d.development.files).get i

structure Origin (d : Spine t ss) (k : Key) where
  index : Index d
  name : Surface.Name
  ascii : Option String
  ty : Surface.Scheme
  original : (site d index).decl.val = .spec name ascii ty
  key : (site d index).scope.key name.val = k
  spec : Classes.Source.SignatureIn (site d index).scope.visible
    ((site d index).prior.constraints (site d index).scope.visible) ty
  issued : (site d index).pub = publication name.val ascii spec
  absent : (site d index).after.vacant k

def origin? (d : Spine t ss) (k : Key) (i : Index d) : Option (Origin d k) :=
  let a := site d i
  match h : a.decl.val with
  | .spec n ascii ty =>
    if key : a.scope.key n.val = k then do
      let spec ← (Classes.Source.signatureIn a.scope.visible (a.prior.constraints a.scope.visible)
        (signatureFuel ty) ty).toOption
      if ok : a.pub = publication n.val ascii spec ∧ a.after.vacant k then
        return ⟨i, n, ascii, ty, h, key, spec, ok.1, ok.2⟩
      else none
    else none
  | _ => none

/-- Both sites index the same linked chain. The original type and
constraints are checked at the val, the original RHS at the later
site. The closed plain body must match the actual addition under
*all* of the declared binders. -/
structure Equation (d : Spine t ss) (k : Key) where
  origin : Origin d k
  index : Index d
  earlier : origin.index < index
  source : Written t (site d index).scope (site d index).decl.val k
  bound : source.xs.length ≤ arity origin.spec.sig.result
  frozen : (site d index).prior.specs.lookup k = some (origin.spec.sig.params, origin.spec.qualified)
  absent : (site d index).before.vacant k
  body : Checked (site d index).before (site d index).scope.visible origin.spec.sig.params [] Fin.elim0
    source.closed.val origin.spec.sig.result
  added : Added (site d index).before k origin.spec.qualified.lower (abstractBody origin.spec.qualified body.term)
    (site d index).install.extension
  retained : d.finalInventory.context.qualified.lookup k = some origin.spec.qualified

def checkAt? (d : Spine t ss) {k} (o : Origin d k) (i : Index d) : Option (Equation d k) := do
  let a := site d i
  let sig := o.spec.sig
  let q := o.spec.qualified
  let src ← written? t a.scope k a.decl.val
  if ok : o.index < i ∧ src.xs.length ≤ arity sig.result ∧ a.prior.specs.lookup k = some (sig.params, q) ∧
      a.before.vacant k ∧ d.finalInventory.context.qualified.lookup k = some q then
    let key := if TupleShape.clear sig.result then none else o.spec.shape.map Subtype.val
    unless TupleShape.clear sig.result || key.isSome do none
    let fuel := 4 * a.decl.span.stop.offset + 1
    let hook := d.hooks.runGroup a.before a.rules a.types
    let check := representationKeys src.xs (synthGroup a.before hook a.scope.visible sig.params fuel)
    let term ← (check [] Fin.elim0 (.empty _) src.closed (some sig.result) (key.map Subtype.val)).toOption
    let b ← (requireType src.closed.span sig.result term).toOption
    let ⟨h⟩ ← added? k q.lower (abstractBody q b.term) a.install.extension
    return ⟨o, i, ok.1, src, ok.2.1, ok.2.2.1, ok.2.2.2.1, b, h, ok.2.2.2.2⟩
  else none

def reservations (d : Spine t ss) : List Key :=
  (sites d.development.files).filterMap fun a => a.pub.forwardSpec.map fun n => a.scope.key n.1

def equation? (d : Spine t ss) (k : Key) : Option (Equation d k) := do
  let indices := List.finRange (sites d.development.files).length
  let o ← indices.findSome? (origin? d k)
  indices.findSome? (checkAt? d o)

/-- Check both directions of coverage. A misspelled request, a
reservation without a later RHS or a duplicate cannot pass. -/
structure Linked (t : Surface.Target) (ss : Sources) (keys : List Key) where
  spine : Spine t ss
  unique : keys.Nodup
  exactKeys : (reservations spine).Perm keys
  equations : ∀ k ∈ keys, (equation? spine k).isSome

def certify (d : Spine t ss) (keys : List Key) : Check (Linked t ss keys) :=
  if ok : keys.Nodup ∧ (reservations d).Perm keys then
    (CrossTarget.checkAll (fun k =>
      if h : (equation? d k).isSome then .ok ⟨h⟩
      else reject default s!"no checked pure implementation of {repr k}") keys).map
        fun hs => ⟨d, ok.1, ok.2, hs.down⟩
  else reject default "missing or duplicate forward specification"

def Linked.equation {keys} (b : Linked t ss keys) (k : Key) (h : k ∈ keys) : Equation b.spine k :=
  (equation? b.spine k).get (b.equations k h)

/-- The same entry point for an already certified literal parse. -/
def linkParsed (t : Surface.Target) (fs : Shallow.Parsed ss) (keys : List Key)
    (profile : Standard.Profile t := {}) : Check (Linked t ss keys) := do
  let p ← Standard.prepare t fs.val (profile := profile)
  let incl := Component.right (a := rules t) (b := p.rules) (D := p.types) rfl
  let hooks := (adapter p keys).hooks
  let b ← linkFilesWith _ p.types hooks fs.val
  certify (.ofCombined p incl hooks ⟨fs.val, fs.property, b⟩) keys

/-- Opt in by canonical signature keys. Ordinary local definitions
and provider-specific keys continue through their usual policies. -/
def linkSources (t : Surface.Target) (ss : Sources) (keys : List Key)
    (profile : Standard.Profile t := {}) : Check (Linked t ss keys) :=
  match h : parseSources ss with
  | .error e => .error e
  | .ok fs => linkParsed t ⟨fs,h⟩ keys profile

end Silmaril.Logic.Lem.Directives.Linker.Forward
