module

public import Silmaril.Logic.Lem.Directives.Linker.Forward.Defs
public import Silmaril.Logic.Lem.Standard.Defs

/-! # A supplement for selected pure Lem representations -/

@[expose] public section
namespace Silmaril.Logic.Lem.Directives.Linker.Forward
open Core Elaboration

/-- Share the ordinary and class planners' bounds across the three
signature checks. This also shares reductions during kernel replay. -/
def signatureFuel (ty : Surface.Scheme) : Nat :=
  if (Classes.Source.predicates ty).isEmpty then 4 * ty.body.span.stop.offset + 1 else 512

/-- Only an ordinary signature or a regular class signature may be
forwarded. In particular a primitive or an unavailable slot keeps its
own installer. Propagate any earlier policy rejection unchanged. -/
def plan (base : Planner) (keys : List Key) (t : Surface.Target) (s : Scope) (d : Surface.Decl) :
    Option (Check Publication) :=
  match d.val with
  | .spec n ascii ty =>
    if !keys.contains (s.key n.val) then none else some do
      if Library.Boolean.ops.any (fun o => o.key == s.key n.val) then
        reject d.span "forwarded val has a dedicated Boolean policy"
      let fuel := signatureFuel ty
      let a ← Classes.Source.signatureIn s.visible (Classes.Adapter.proposedClass t s.visible fuel) fuel ty
      if let some action := base t s d then
        let old ← action
        let expected := if a.needs.isEmpty then
          ascii.map fun name => specPub n.val name a.sig (a.shape.map Subtype.val)
        else some (Classes.Adapter.signatureNames n.val ascii a)
        unless expected = some old do reject d.span "forwarded val has a dedicated installer"
      return publication n.val ascii a
  | .directive (.termRep _ .function path ..) => do
    let ⟨k, _⟩ ← (address s.visible .function path).toOption
    guard (keys.contains k)
    return do
      let some _ := written? t s k d.val | reject d.span "expected a fresh pure function representation"
      if let some action := base t s d then
        let old ← action
        unless old = annotateKey k do reject d.span "representation has a dedicated installer"
      return annotateKey k
  | _ => none

variable {t : Surface.Target} {r : Rules} {D : TypeModel}
    (inc : Component (rules t) r D) (cls : Component (Classes.Adapter.rules t) r D)
    (w : World) (hr : w.rules = some r) (s : Scope)

def reserve (l : Surface.Span) (n : Surface.Name) (ascii : Option String) (ty : Surface.Scheme)
    (p : Publication) : Check (CheckedInstallation w s ⟨l, .spec n ascii ty⟩ p) :=
  let info := prior w hr cls.notes s
  (Classes.Source.signatureIn s.visible (info.constraints s.visible) (signatureFuel ty) ty).bind fun a => do
  let k := s.key n.val
  if ok : p = publication n.val ascii a ∧ w.lookup k = none ∧ w.familyAt k = none then
    let note := cls.note hr (.specification k (a.sig.params, a.qualified))
    have rule := Reserves.spec w hr cls.notes (l := l) (n := n) (ascii := ascii) a ok.2.1 ok.2.2
    return ⟨_, .note w note, _, hr, .inl (inc.rules.2.2.1 _ _ _ _ _ (ok.1.symm ▸ rule))⟩
  else reject l "conflicting forward signature"

def implement (go : Classes.Adapter.CheckChildren w s.visible) (d : Surface.Decl) (k : Key)
    (a : Written t s d.val k) {pub} (hp : pub = annotateKey k) : Check (CheckedInstallation w s d pub) :=
  let info := prior w hr cls.notes s
  match frozen : info.specs.lookup k with
  | none => reject d.span "missing preceding forward signature"
  | some (ps, q) =>
    if ok : w.lookup k = none ∧ w.familyAt k = none ∧ a.xs.length ≤ arity q.plain.body then
      (Classes.Adapter.expectedKey s.visible (some k) q.plain d.span).bind fun key =>
      let check := fun ps => representationKeys a.xs (go ps)
      (Classes.Adapter.checkChild check info.context ps [] a.closed Fin.elim0 q.plain.body key).bind
        fun ⟨(b, c), hb, hc⟩ => do
      let add := Extension.add w k q.lower (abstractBody q b) ok.1
      let note := cls.note hr (.definition k q)
      let f := add.comp (.note (w.extend k q.lower (abstractBody q b)) note)
      have rule := Implements.define w hr cls.notes a b frozen ok.1 ok.2.1 ok.2.2 hb
      return Installation.step f hr [c] (inc.declarationStep _ _ _ _ _ _ (hp.symm ▸ rule)) (by simpa using hc)
    else reject d.span "duplicate subject or too many representation formals"

def hooks (keys : List Key) (base : Hooks (some r) D) : Hooks (some r) D where
  plan := plan base.plan keys
  installKeys w hr _ s d p go :=
    match d with
    | ⟨l, .spec n ascii ty⟩ =>
      if keys.contains (s.key n.val) then some (reserve inc cls w hr s l n ascii ty p) else none
    | d => do
      let [k] := p.subjects | none
      unless keys.contains k do none
      let some a := written? t s k d.val | none
      if h : p = annotateKey k then return implement inc cls w hr s go d k a h
      else return reject d.span "conflicting representation publication"

/-- The low-level hooks issue reservations. Use the complete batch
checker before treating them as implementations. -/
def adapter (p : Standard.Prepared t) (keys : List Key) : Adapter ((rules t).union p.rules rfl) p.types :=
  fun r i =>
    let left := (Component.left (a := rules t) (b := p.rules) rfl).trans i
    let right := (Component.right (a := rules t) (b := p.rules) rfl).trans i
    let base := p.adapter r right
    Standard.protectSites ((hooks left (p.classes.trans right) keys base).orElse base)

end Silmaril.Logic.Lem.Directives.Linker.Forward
