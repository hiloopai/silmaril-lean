module

public import Silmaril.Logic.Lem.Directives.Family.Indexed.Defs
public import Silmaril.Logic.Lem.Directives.Family.Priority.Check

/-! # Link and select indexed constructor families at the original declaration -/

@[expose] public section
namespace Silmaril.Logic.Lem.Directives.Family.Indexed
open Core Elaboration
open Numeric.Adapter.Constrained (Site)
variable {w z : World} {n b : Nat}

def origin? (i : Site w) (ns : Namespace) (p : Surface.Path) (k : Key) : Option (Origin i ns p k) :=
  match hf : w.familyAt k with
  | none => do
    let ctx := (i.inventory ns).context
    let ⟨e, he⟩ ← Classes.Adapter.expose w ctx k
    if ok : ctx.methods.lookup k = none ∧ ctx.preferred k = k ∧ (Classes.Link.tagged e || plain ns p k e.1) then
      return .global e hf ok.1 ok.2.1 he ok.2.2
    else none
  | some f =>
    if vacant : w.lookup k = none then
      match hq : i.table.lookup k with
      | none =>
        if clear : Numeric.Adapter.Constrained.marked ns k = false ∧ Shape.familyNotes w.rules w.notes k = [] then
          some (.sized f vacant hf hq clear.1 clear.2)
        else none
      | some q => do
        let ⟨g, eq⟩ ← Numeric.Adapter.Constrained.recover q f
        return .mixed q g vacant hq (hf.trans (congrArg some eq))
    else none

def member (i : Site w) (ns : Namespace) (p : Surface.Path) (a : Numeric.Ty n b) :
    Check (Member i ns p a) := do
  let ⟨k, hk⟩ ← Linker.address ns .function p
  if ok : ns.unavailableAt k = none then
    let some o := origin? i ns p k | reject p.root.span "missing or ambiguous constructor scheme"
    let s := o.profile.scheme
    let some m := Numeric.Adapter.determine? s [] (result s.body) a p.root.span
      | reject p.root.span "constructor result does not determine an admitted instance"
    return ⟨k, hk, ok, o, m⟩
  else reject p.root.span "unavailable pattern constructor"

def optionalCase {paths} {a : Numeric.Ty n b} (i : Site w) (ns : Namespace) (ex : Bool)
    (ms : Members i ns paths a) :
    (c : Option Surface.Path) → Check ((p : Surface.Path) → c = some p → Eliminator ex ms p)
  | none => .ok (fun _ h => nomatch h)
  | some p => do
    let sp := p.root.span
    let ⟨k, hk⟩ ← Linker.address ns .function p
    if ok : ns.unavailableAt k = none then
      let some o := origin? i ns p k | reject sp "missing or ambiguous case function scheme"
      if shape : Case.shape ex ms o.profile then
        let s := o.profile.scheme
        let some fit := Numeric.Adapter.determine? s [] (Case.indices s.body) (.arr (Case.lift a) (.param 0)) sp
          | reject sp "scrutinee and result do not determine an admitted case instance"
        if full : Numeric.Solver.compatible [] (s.body.subst fit.types fit.sizes) (Case.expected ex ms) then
          let op : Eliminator ex ms p :=
            ⟨k, hk, ok, o, shape, fit, fun ν => Numeric.Solver.compatible_sound full ν (by simp [Numeric.Satisfies])⟩
          return fun _ h => Option.some.inj h ▸ op
        else reject sp "case function does not match the ordered constructor fields"
      else reject sp "invalid case function arity or result parameter"
    else reject sp "unavailable case function"

def check (t : Surface.Target) (i : Site w) (ns : Namespace) (sp : Surface.Span) :
    (d : Surface.DeclNode) → Check (Registration t i ns d)
  | .directive (.patternMatch ts ex p xs paths op) => do
    if on : selected t ts then
      let ⟨k, hk⟩ ← Linker.address ns .ty p
      let ps := Numeric.Source.partition xs
      if distinct : ps.types.Nodup ∧ ps.sizes.Nodup then
        let ⟨a, ha⟩ ← Numeric.Source.lowerTypeIn ns ps (4 * sp.stop.offset + 1)
          ⟨sp, Inactive.TypeRep.subject p xs⟩
        let ms ← gather fun j => member i ns (paths.get j) a
        if unique : (List.ofFn fun j => (ms j).key).Nodup then
          let ec ← optionalCase i ns ex ms op
          return ⟨ts, ex, p, xs, paths, op, rfl, on, k, hk, distinct, a, ha, ms, unique, ec⟩
        else reject sp "repeated pattern constructor identity"
      else reject sp "duplicate family parameter"
    else reject sp "family is excluded from this target"
  | _ => reject sp "expected a pattern_match declaration"

def rules (t : Surface.Target) : Rules where
  target := t
  declaration a s d pub v := pub = {} ∧ v = a ∧
    ∃ (w : World) (i : Site w), a = w.frame ∧ Nonempty (Registration t i s.visible d.val)

variable {t : Surface.Target} {r : Rules} {D T : TypeModel}

/-- Extend the same policy that recorded the qualification notes. The
registration does not install a selector, an instance or a value. -/
def extend (a : Adapter r D) (cls : Component (Classes.Adapter.rules t) r D)
    (mix : Component (Numeric.Adapter.Constrained.rules t T) r D) :
    Adapter (r.union (rules t) cls.rules.1.symm) D := fun policy inc =>
  have same : r.target = (rules t).target := cls.rules.1.symm
  let lhs := (Component.left same).trans inc
  let rhs := (Component.right same).trans inc
  let extra : Hooks (some policy) D := {
    plan dst _ d := match d.val with
      | .directive (.patternMatch ts _ _ _ _ _) =>
        if dst == t && selected t ts then some (.ok {}) else none
      | _ => none
    installStep w hr _ s d pub _ :=
      if d.val matches .directive (.patternMatch ..) then some <| do
        let i := Numeric.Adapter.Constrained.site (cls.trans lhs) (mix.trans lhs) hr
        let ⟨q⟩ ← (check t i s.visible d.span d.val).map ULift.up
        if h : pub = {} then
          return ⟨w, .id w, policy, hr, .inl (rhs.rules.2.2.1 _ _ _ _ _ ⟨h, rfl, w, i, rfl, ⟨q⟩⟩)⟩
        else reject d.span "unexpected family publication"
      else none }
  extra.orElse (a _ lhs)

/-- Project the same class components at each preceding cut. -/
def prior (i : Site z) (s : CrossTarget.Scheduled.Site z) : Site s.before :=
  ⟨i.policy, s.through.rules_eq.symm.trans i.enabled, i.cls, i.numeric⟩

variable {ns names ty ps} (c : Priority.Column ns names ty ps) (t : Surface.Target)
    (i : Site z) (hist : List (CrossTarget.Scheduled.Site z))

/-- The history ends at the use. The winning registration therefore
also witnesses prior lexical recognition of every requested head. -/
structure Winner where
  site : CrossTarget.Scheduled.Site z
  first : Priority.latest c t hist = some site
  eligible : Priority.status c t site = .eligible
  registered : Registration t (prior i site) site.scope.visible site.decl.val
  exactCheck : check t (prior i site) site.scope.visible site.decl.span site.decl.val = .ok registered
  subject : registered.key = c.key
  members : c.requests.map Priority.Request.signature ⊆ registered.signatures

/-- Never retry an older family after a typing or arity failure. -/
def choose : Check (Winner c t i hist) :=
  match first : Priority.latest c t hist with
  | none => reject ty.root.span "no matching explicit registration"
  | some s =>
    if eligible : Priority.status c t s = .eligible then
      match h : check t (prior i s) s.scope.visible s.decl.span s.decl.val with
      | .error err => .error err
      | .ok q =>
        if ok : q.key = c.key ∧ c.requests.map Priority.Request.signature ⊆ q.signatures then
          .ok ⟨s, first, eligible, q, h, ok.1, ok.2⟩
        else reject s.decl.span "constructor column does not match the winning family"
    else reject s.decl.span "unresolved pattern family header"

end Silmaril.Logic.Lem.Directives.Family.Indexed
