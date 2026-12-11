module

public import Silmaril.Logic.Lem.Elaboration.Layout.Check
public import Silmaril.Logic.Lem.Directives.Linker.Boolean
public import Silmaril.Logic.Lem.Directives.Linker.Field.Formals
public import Silmaril.Logic.Lem.Directives.Linker.Plan
public import Silmaril.Logic.Lem.Directives.Linker.Presentation

/-! # Composable file and expression hooks for Lem directives -/

@[expose] public section
namespace Silmaril.Logic.Lem.Directives.Linker
open Core Elaboration
variable {t : Surface.Target} {r : Rules} {w : World}

/-- Transport the saved equation by uniqueness of the entry at this key.
No decidable equality on opaque global symbols is required. -/
def verifyStored : Verifier := fun w k sig sym h b => do
  let old ← w.bodyAt k
  let atEntry (c : Entry w.frag) :=
    {term : Body w.frag c.1 // @Term.value _ w.types _ _ w.runtime term = w.runtime c.1 c.2}
  let prev : atEntry ⟨old.scheme, old.sym⟩ := ⟨old.term, (funext old.agrees).symm⟩
  let saved : atEntry ⟨sig.scheme, sym⟩ := Option.some.inj (old.found.symm.trans h) ▸ prev
  let ⟨same⟩ ← compareFunctionsWith w.symbolEq (s := sig.scheme) b saved.val
  return ⟨(same w.types w.runtime).trans saved.property⟩

def verify : Verifier := fun w k sig sym h b =>
  verifyStored w k sig sym h b <|> verifyBoolean 8 w k sig sym h b

/-- Local binders have priority. A marked reference with no certified body
is an error. The use site never re-elaborates a stored expression. -/
def reference (inc : (rules t).Included r) (hr : w.rules = some r)
    (ns : Namespace) (ps ls : List String) (Γ : Ctx ps.length ls.length)
    (p : Surface.Path) (hint : Option (Ty ps.length)) :
    Option (Check (Synth w ns ps ls Γ (.ident p))) := do
  if hl : ls.finIdxOf? p.root.val = none then
    let ⟨k, hk⟩ ← (ns.resolve p.root.span (components p)).toOption
    if mark : marked t ns p k then
      return do
        let some b := w.inlineAt k | reject p.root.span "missing certified inline body"
        let args ← instanceArgs (ps := ps) b.scheme hint p.root.span
        let ref : Ref w.frag ps.length := ⟨b.scheme, b.sym, args⟩
        return ⟨ref.type, unfoldRef inc hr hl hk mark ref b.found b.term (funext b.agrees).symm⟩
    else none
  else none

def expressionGroup (inc : (rules t).Included r) (hr : w.rules = some r) :
    GroupExpressionHook w := fun ns ps go ls Γ δ e hint _ =>
  match e with
  | ⟨_, .ident p⟩ => reference inc hr ns ps ls Γ p hint
  | ⟨_, .app f x⟩ =>
    if mark : inlineHead t ns ls f.val then some (applicationKeys inc hr go ls Γ δ f x hint mark)
    else ordinaryAppKeys t go ls Γ δ f x hint
  | _ => none

def expression (inc : (rules t).Included r) (hr : w.rules = some r) : ExpressionHook w :=
  fun ns ps go ls Γ e hint => expressionGroup inc hr ns ps (ungrouped go) ls Γ (.empty Γ) e hint none

variable {s : Scope} {d : Surface.Decl} {p : Publication}

def preserve (inc : (rules t).Included r) (hr : w.rules = some r)
    (h : Preserves t w.frame s d p w.frame) : CheckedInstallation w s d p :=
  ⟨w, .id w, r, hr, .inl (inc.2.2.1 _ _ _ _ _ h)⟩

theorem fresh_denotes (k : Key) (sig : Signature) (b : Body w.frag sig.scheme) :
    Denotes w.frame (w.extend k sig.scheme b).frame k sig b :=
  ⟨rfl, .inr .fresh, by simp [World.frame, World.extend], rfl⟩

variable {D : TypeModel}

def commit (inc : Component (rules t) r D) (hr : w.rules = some r) {v : World} (e : Extension w v)
    {sig : Signature} {rhs : Surface.Expr} (b : Checked w s.visible sig.params [] Fin.elim0 rhs.val sig.result)
    (rule : Installs t w.frame s d p v.frame [premise w.frame s sig rhs b.term]) :
    CheckedInstallation w s d p :=
  Installation.step e hr [b.declPremise] (inc.declarationStep _ _ _ _ _ _ rule)
    (by simpa [DeclPremise.Lowered, Checked.declPremise] using b.lowers)

def create (inc : Component (rules t) r D) (hr : w.rules = some r) (go : Bodies w s.visible)
    (x : String) (count : Nat) (rhs : Surface.Expr)
    (plan : Plans t s d.val (.template (s.key x) (some x) count rhs)) :
    Check (CheckedInstallation w s d (templatePub (s.key x) (some x))) :=
  (checkFresh go rhs (s.pending.lookup x)).bind fun b => do
    if fresh : w.lookup (s.key x) = none then
      if bound : count ≤ arity b.sig.result then
        let e := Extension.add w (s.key x) b.sig.scheme b.checked.term fresh
        let den := fresh_denotes (w := w) (s.key x) b.sig b.checked.term
        return commit inc hr e (sig := b.sig) (rhs := rhs) b.checked
          (Installs.fresh (w := w.frame) (sig := b.sig) b.checked.term plan fresh bound b.agrees den)
      else reject d.span "too many inline formals"
    else reject d.span "duplicate linked identity"

def replaceAt (inc : Component (rules t) r D) (hr : w.rules = some r) (verify : VerifierAt w)
    (go : Bodies w s.visible) (k : Key) (count : Nat) (rhs : Surface.Expr)
    (plan : Plans t s d.val (.template k none count rhs)) :
    Check (CheckedInstallation w s d (templatePub k none)) :=
  (checkReplacementAt verify go k count rhs).bind fun b => do
    if bound : count ≤ arity b.sig.result then
      let den : Denotes w.frame w.frame k b.sig b.checked.term := ⟨rfl, b.symbol, b.lookup, b.eqn.symm⟩
      let saved : SavedBody w.runtime w.lookup k :=
        ⟨b.sig.scheme, b.symbol, b.lookup, b.checked.term, congrFun b.eqn.symm⟩
      return commit inc hr (.replace w k saved) (sig := b.sig) (rhs := rhs) b.checked
        (Installs.replace (w := w.frame) (sig := b.sig) b.checked.term plan bound den)
    else reject d.span "too many representation formals"

def replace (inc : Component (rules t) r D) (hr : w.rules = some r) (verify : Verifier)
    (go : Bodies w s.visible) (k : Key) (count : Nat) (rhs : Surface.Expr)
    (plan : Plans t s d.val (.template k none count rhs)) :
    Check (CheckedInstallation w s d (templatePub k none)) :=
  replaceAt inc hr (verify w) go k count rhs plan

def executeAt (inc : Component (rules t) r D) (hr : w.rules = some r)
    (verify : VerifierAt w) (go : Bodies w s.visible) :
    (cmd : Command) → Plans t s d.val cmd → Check (CheckedInstallation w s d (cmd.publication s))
  | .spec .., h => .ok (preserve inc.rules hr (.spec h))
  | .ignore, h => .ok (preserve inc.rules hr (.ignore h))
  | .typeRep _, h => .ok (preserve inc.rules hr (.typeRep h))
  | .admin sym _, h =>
    if known : known w.frame s sym then
      if free : renameFree t s d.val sym then .ok (preserve inc.rules hr (.metadata h known free))
      else reject d.span "duplicate module rename"
    else reject d.span "directive has no preceding linked subject"
  | .template k (some x) count rhs, h =>
    if localKey : k = s.key x then create inc hr go x count rhs (localKey ▸ h)
    else reject d.span "definition outside the declaring module"
  | .template k none count rhs, h => replaceAt inc hr verify go k count rhs h

def execute (inc : Component (rules t) r D) (hr : w.rules = some r)
    (verify : Verifier) (go : Bodies w s.visible) :
    (cmd : Command) → Plans t s d.val cmd → Check (CheckedInstallation w s d (cmd.publication s)) :=
  executeAt inc hr (verify w) go

/-- Access to the enclosing policy and scope for finding dependencies of
a replacement. The required equation is still about this world's runtime. -/
abbrev SiteVerifier (r : Rules) (D : TypeModel) :=
  (w : World) → w.rules = some r → w.types = D → Scope → VerifierAt w

attribute [local instance] Elaboration.instDecidableEqSpan

/-- Match only the generated prefix, including the source locations.
Never interpret a lambda inside the operand as representation formals. -/
def matchFormals : (xs : List Surface.Name) → (ps : List Surface.Pattern) →
    Option (PLift (ps = xs.map variablePattern))
  | [], [] => some ⟨rfl⟩
  | ⟨l, x⟩ :: xs, ⟨m, .app ⟨⟨n, y⟩, []⟩ []⟩ :: ps =>
    if h : m = l ∧ n = l ∧ y = x then
      (matchFormals xs ps).map fun eq => ⟨by rw [h.1, h.2.1, h.2.2, eq.down]; rfl⟩
    else none
  | _, _ => none

/-- A representation formal binds its declared domain even if its name
is a constructor. Delegate the intact operand in the *same* namespace,
so ordinary pattern resolution there is unaffected. -/
def representationKeys {ns ps} (xs : List Surface.Name) (go : RecurKeys w ns ps) :
    RecurKeys w ns ps := fun ls Γ δ e hint group =>
  match xs, e with
  | x :: xs, ⟨l, .lambda pats rhs⟩ => do
    let some ⟨eq⟩ := matchFormals (x :: xs) pats | reject l "incorrect representation prefix"
    let some a := hint | reject l "missing representation signature"
    if group.isNone && !TupleShape.clear a then reject l "missing representation grouping"
    let some key := Shape.keyAt a (group.getD a) | reject l "invalid representation grouping"
    let some args := Field.openFormals (x :: xs) ⟨ls, Γ, a⟩ δ key | reject l "invalid representation prefix"
    let i := args.input
    let expected := if TupleShape.clear i.result then none else some args.group.val
    let b ← requireType l i.result (← go i.locals i.ctx args.keys rhs (some i.result) expected)
    return ⟨a, args.formals.close b.term, by rw [eq]; exact args.formals.lowers b.term b.lowers⟩
  | [], e => go ls Γ δ e hint group
  | _, e => reject e.span "missing representation prefix"

/-- Signed definitions and replacements inherit the grouping of the
canonical key. Alias spellings must not supply a second scheme. -/
def templateBodies (scope : Scope) (cmd : Command) (go : (ps : List String) → RecurKeys w scope.visible ps) :
    Bodies w scope.visible := fun ps ls Γ e hint => do
  if let .template k fresh .. := cmd then
    if let some a := hint then
      unless TupleShape.clear a || fresh.any (fun x => (scope.pending.lookup x).isNone) do
        let some shape := scope.visible.schemeKey k ⟨ps.length, a⟩
          | reject e.span "unknown tuple grouping for signed template"
        return ← go ps ls Γ (.empty Γ) e hint (some shape.val)
  (go ps).plain ls Γ e hint

/-- Recompute the typed proposal at the exact preceding scope. The
publication must agree with the job retained by the lexical pass. -/
def installAt (inc : Component (rules t) r D) (agreement : SiteVerifier r D)
    (w : World) (hr : w.rules = some r) (hd : w.types = D) (scope : Scope) (decl : Surface.Decl)
    (pub : Publication) (go : (ps : List String) → RecurKeys w scope.visible ps) :
    Option (Check (CheckedInstallation w scope decl pub)) :=
  (propose t scope decl.span decl.val).map fun result => result.bind fun ⟨cmd, h⟩ =>
    if same : cmd.publication scope = pub then
      let go := match decl.val with
        | .directive (.termRep _ .function _ xs (.replacement _)) => fun ps => representationKeys xs (go ps)
        | _ => go
      (executeAt inc hr (agreement w hr hd scope) (templateBodies scope cmd go) cmd h).map fun i => same ▸ i
    else reject decl.span "directive publication does not match its source"

def hooksAt (inc : Component (rules t) r D) (agreement : SiteVerifier r D) : Hooks (some r) D where
  plan target scope decl :=
    (propose target scope decl.span decl.val).map fun result => result.map (·.val.publication scope)
  installKeys := installAt inc agreement
  installStep w hr hd scope decl pub go :=
    installAt inc agreement w hr hd scope decl pub (fun ps => ungrouped (go ps))
  expressionGroup _ hr _ := expressionGroup inc.rules hr
  expression _ hr _ := expression inc.rules hr

def hooks (inc : Component (rules t) r D) (agreement : Verifier := verify) : Hooks (some r) D :=
  hooksAt inc (fun w _ _ _ => agreement w)

def adapter (t : Surface.Target) (D : TypeModel) : Adapter (rules t) D :=
  fun _ inc => hooks inc

end Silmaril.Logic.Lem.Directives.Linker
