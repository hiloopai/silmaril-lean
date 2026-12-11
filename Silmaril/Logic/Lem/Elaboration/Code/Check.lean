module

public import Silmaril.Logic.Lem.Elaboration.Code.Defs
public import Silmaril.Logic.Lem.Elaboration.Expression.Check

/-! # Check obligations against the preceding definitions -/

@[expose] public section
namespace Silmaril.Logic.Lem.Elaboration

structure Definition (w : World) (ns : Namespace) (e : Surface.Expr) (spec : Option Signature) where
  sig : Signature
  body : Checked w ns sig.params [] Fin.elim0 e.val sig.result
  agrees : Admitted w ns e.val spec sig body.term

/-- Only the type crosses the proposal boundary. The normal expression
checker constructs the term and lowering evidence in the preceding world. -/
def checkEligible (fuel : Nat) (w : World) (hook : GroupExpressionHook w) (ns : Namespace)
    (e : Surface.Expr) (scheme : Core.Scheme) (allowed : Annotation.Proposable ns e.val scheme) :
    Check {d : Definition w ns e none // d.sig.scheme = scheme ∧ Proposed w ns e.val d.sig d.body.term} := do
  let ⟨sig, exactType⟩ := asSignature (inferredNames scheme.arity) scheme (by simp [inferredNames])
  if used : sig.UsesParams then
    -- The carrier proposal contains no grouping. Derive the key in the
    -- preceding scope, then check every use at the same key we export.
    let b ← checkBodyGroup fuel w hook ns sig e (Shape.exportKey w ns none e sig)
    let ok : Proposed w ns e.val sig b.term := ⟨exactType.symm ▸ allowed, used, b.lowers⟩
    return ⟨⟨sig, b, .inr ⟨rfl, .inr (.inr (.inl ok))⟩⟩, exactType, ok⟩
  else reject e.span "proposed scheme has duplicate or unused type parameters"

def checkProposalKeys (fuel : Nat) (w : World) (hook : GroupExpressionHook w) (ns : Namespace)
    (e : Surface.Expr) (bare : Annotation.Source.node e.val = []) (scheme : Core.Scheme) :
    Check {d : Definition w ns e none // d.sig.scheme = scheme ∧ Proposed w ns e.val d.sig d.body.term} :=
  checkEligible fuel w hook ns e scheme (.inl bare)

def checkProposal (fuel : Nat) (w : World) (hook : ExpressionHook w) :=
  checkProposalKeys fuel w hook.withoutKeys.withoutGroup

/-- A registered inline or another reserved occurrence can prevent
ordinary resolution. Generalize its signature view, then lower the
whole original RHS under the active hooks. Principality here concerns
only the resolved view. The hook may elaborate a different term. -/
def registeredDefinition (fuel : Nat) (w : World) (hook : GroupExpressionHook w) (ns : Namespace)
    (e : Surface.Expr) (bare : Annotation.Source.node e.val = []) :
    Option (Check {d : Definition w ns e none // Proposed w ns e.val d.sig d.body.term ∧
      ∃ b, Principal w ns e.val d.sig.scheme b}) := do
  let u ← resolveExpr w.signatures ns fuel [] e
  let g ← (generalizeResolved (w := w) e.span ⟨u.val, u.property.of_signatures⟩).toOption
  guard (g.sig.scheme.arity != 0)
  return do
    let ⟨d, eq, valid⟩ ← checkProposalKeys fuel w hook ns e bare g.sig.scheme
    return ⟨d, valid, eq.symm ▸ Exists.intro g.body.term g.principal⟩

/-- Recheck annotations before introducing any synthetic parameter.
A missing ordinary variable alone says nothing about length variables. -/
def groundBinding? (ns : Namespace) (fuel : Nat) (e : Surface.ExprNode) : Option (PLift (Annotation.GroundBinding ns e)) :=
  if h : Annotation.bindingHead e then do
    let ts := Annotation.Source.node e
    let ks ← (gather fun i : Fin ts.length => lowerTypeIn ns [] fuel (ts.get i)).toOption
    return ⟨h, fun i => ⟨(ks i).val, (ks i).property⟩⟩
  else none

/-- Keep the unobserved domain polymorphic. No type is guessed from
the Boolean result and neither binder is removed from the check. -/
def quantifiedProjection? : (e : Surface.ExprNode) → Option {sig // QuantifiedProjection e sig}
  | .quant _ [.name x, .name y] ⟨_, .ident ⟨z, []⟩⟩ =>
    if h : x.val ≠ y.val ∧ (z.val = x.val ∨ z.val = y.val) then
      some ⟨_, .pair h.1 h.2⟩
    else none
  | _ => none

section
open Core
variable {w : World} {ns : Namespace} {e : Surface.ExprNode} {s : Scheme}

theorem SchemeAlias.of_resolved {p : Surface.Path} {c : w.frag.Const s}
    (r : Resolved w ns [] (.ident p) (.global c)) :
    SchemeAlias w ns (.ident p) s (.global ⟨s, c, Ty.param⟩) := by
  cases r with | global _ _ key sym => exact ⟨p, _, c, rfl, key, sym, rfl⟩

theorem SchemeAlias.lowers {sig : Signature} {t : Body w.frag sig.scheme}
    (h : SchemeAlias w ns e sig.scheme t.erase) :
    Lowers w ns sig.params [] Fin.elim0 e sig.result t.erase := by
  obtain ⟨p, k, c, rfl, res, found, eq⟩ := h
  exact (Resolved.global c rfl res found).lowers t.erase_typed (by rw [eq]; rfl)

/-- Called only after ordinary resolution, hook dispatch and failed
principal inference. Decline ambiguous tuple groupings. The argument
vector is fixed by the declaration, never inferred from the result. -/
def schemeAlias? : (src : Surface.Expr) → {u // Resolved w ns [] src.val u} →
    Option {d : Definition w ns src none // SchemeAlias w ns src.val d.sig.scheme d.body.term.erase}
  | ⟨_, .ident p⟩, ⟨.global (s := sig) c, ok⟩ => do
    guard (TupleShape.clear sig.body)
    let a := asSignature (inferredNames sig.arity) sig (by simp [inferredNames])
    guard (decide (a.val.params.Nodup ∧ ¬ a.val.UsesParams))
    let r := Ref.mk sig c Ty.param
    have hr : r.type = sig.body := sig.body.subst_id
    let val : {b : Body w.frag sig // SchemeAlias w ns (.ident p) sig b.erase} :=
      ⟨r.term hr, (r.erase_term hr).symm ▸ SchemeAlias.of_resolved ok⟩
    let u : {b : Body w.frag a.val.scheme // SchemeAlias w ns (.ident p) a.val.scheme b.erase} :=
      a.property.symm ▸ val
    return ⟨⟨a.val, ⟨u.val, u.property.lowers⟩, .inr ⟨rfl, .inr (.inr (.inr (.inr (.inl u.property))))⟩⟩, u.property⟩
  | _, _ => none

end

/-- Recheck the complete source under the original hooks. This route
requires visible parameters but makes no principality claim. -/
def checkFormals (fuel : Nat) (w : World) (hook : GroupExpressionHook w) (ns : Namespace)
    (e : Surface.Expr) (err : Surface.Diagnostic) :
    Check {d : Definition w ns e none // InferredFormals w ns e.val d.sig} := do
  let ⟨sig, h⟩ ← Annotation.inferFormals fuel w ns e err
  let b ← checkBodyGroup fuel w hook ns sig e (Shape.exportKey w ns none e sig)
  return ⟨⟨sig, b, .inr ⟨rfl, .inr (.inl (.inr h))⟩⟩, h⟩

def checkDefinitionKeys (k : Option Key) (fuel : Nat) (w : World) (hook : GroupExpressionHook w)
    (propose : Namespace → Surface.Expr → Option Core.Scheme) (ns : Namespace) (e : Surface.Expr) :
    (spec : Option Signature) → Check (Definition w ns e spec)
  | some sig => do
    let key := if TupleShape.clear sig.result then none else k.bind (ns.schemeKey · sig.scheme)
    if k.isSome && !TupleShape.clear sig.result && key.isNone then
      reject e.span "unknown tuple grouping for signed definition"
    return ⟨sig, ← checkBodyGroup fuel w hook ns sig e key, .inl rfl⟩
  | none => do
    let mono := fun (t : Synth w ns [] [] Fin.elim0 e.val) =>
      (⟨⟨[], t.1⟩, t.2, .inl rfl⟩ : Definition w ns e none)
    if fuel == 0 then reject e.span "expression depth exhausted"
    if let some ⟨sig,t,h⟩ := appliedScheme? fuel w hook ns e then
      return ⟨sig,t,.inr ⟨rfl,.inr (.inr (.inr (.inr (.inr h))))⟩⟩
    -- Resolved trees have no annotations. A root hook still has priority.
    if let some u := resolveExpr w ns fuel [] e then
      if let some result := hook ns [] (synthGroup w hook ns [] (fuel - 1)) [] Fin.elim0 (.empty _) e none none then
        return mono (← result.bind (checkListKeys fuel (.empty _) e))
      match generalizeResolved e.span u with
      | .error err =>
        let some d := schemeAlias? e u | throw err
        return d.val
      | .ok g =>
        -- Keep the principal Core witness. The additional pass can only
        -- reject a use which fails at that rigid scheme in the source scope.
        if groupedGlobal u.val || needsCompoundKeys e.val then
          let _ ← checkBodyGroup fuel w hook ns g.sig e (Shape.exportKey w ns none e g.sig)
        return ⟨g.sig, g.body, .inr ⟨rfl, .inl g.principal⟩⟩
    let annotations := Annotation.Source.node e.val
    if bare : annotations = [] then
      if let some ⟨sig, h⟩ := quantifiedProjection? e.val then
        let b ← checkBodyGroup fuel w hook ns sig e
        if retained : QuantifiedProjection.binds b.term.erase then
          return ⟨sig, b, .inr ⟨rfl, .inr (.inr (.inr (.inl ⟨h, retained⟩)))⟩⟩
        reject e.span "quantified domain parameter absent from lowering"
      if let some scheme := propose ns e then
        return (← checkProposalKeys fuel w hook ns e bare scheme).val
      if let some checked := registeredDefinition fuel w hook ns e bare then
        return (← checked).val
    -- A partial pattern may leave even an unused component polymorphic.
    -- Check the joint arrow before attempting a monomorphic specialization.
    if !annotations.isEmpty && (Annotation.formals e.val).1.any Annotation.partialPattern then
      if let .ok d := checkFormals fuel w hook ns e ⟨e.span, "undetermined pattern domain"⟩ then
        return d.val
    let ps := (Annotation.types annotations).eraseDups
    if ps.isEmpty then
      match synthUsing w hook ns [] fuel [] Fin.elim0 e none with
      | .ok t => return mono t
      | .error err =>
        if annotations.isEmpty then throw err
        if let some h := groundBinding? ns fuel e.val then
          if let some scheme := propose ns e then
            if unique : TupleShape.clear scheme.body then
              return (← checkEligible fuel w hook ns e scheme (.inr ⟨h.down, unique⟩)).val
            else reject e.span "unknown tuple grouping in binding proposal"
        return (← checkFormals fuel w hook ns e err).val
    match synthUsing w hook ns ps fuel [] Fin.elim0 e none with
    | .error err => return (← checkFormals fuel w hook ns e err).val
    | .ok ⟨a, body⟩ =>
      let sig : Signature := ⟨ps, a⟩
      if ok : sig.UsesParams then
        return ⟨sig, body, .inr ⟨rfl, .inr (.inl (.inl ⟨rfl, ok⟩))⟩⟩
      else
        let used := (Inference.instantiate (n := 0) sig.scheme 0).vars
        let unused := ps.zipIdx.filterMap fun (x, i) => if used.contains i then none else some x
        reject e.span s!"ambiguous annotation variables absent from the definition type: {repr unused}"

def checkDefinitionUsing (fuel : Nat) (w : World) (hook : ExpressionHook w) :=
  checkDefinitionKeys none fuel w hook.withoutKeys.withoutGroup

/-- Standalone expression checking with no scheme proposals. -/
def checkDefinitionWith (fuel : Nat) (w : World) (hook : ExpressionHook w) :=
  checkDefinitionUsing fuel w hook (fun _ _ => none)

def requireInputs {n} (span : Surface.Span) (proposed : Option (List (String × Core.Ty n))) :
    Check {extra // proposed = some extra} :=
  match proposed with
  | none => reject span "unresolved claim dictionary inputs"
  | some xs => .ok ⟨xs, rfl⟩

/-- Infer a polymorphic context only at the outermost unrestricted
universal of a logical claim. Recheck the matrix at the rigid domains. -/
def universalClaimKeys? (fuel : Nat) (w : World) (hook : GroupExpressionHook w) (ns : Namespace)
    (e : Surface.ExprNode) :
    Option (Check (ClaimBody w ns e)) :=
  match head : leadingUniversal e with
  | none => none
  | some (bs, body) =>
    match names : universalNames bs with
    | none => none
    | some ls =>
      if ok : ls.Nodup ∧ ∀ x ∈ ls, ns.constructorAt [x] = none then do
        let u ← resolveExpr (w.claimSignatures ns) ns fuel ls body
        match domains : inferDomains u.val with
        | none => none
        | some ds => some do
          let ⟨extra, h⟩ ← requireInputs body.span ((matrixInputs ds.ctx u.val).map List.eraseDups)
          if valid : validInputs extra ls then
            let Γ := inputCtx ds.ctx extra
            let t ← requireType body.span .bool
              (← synthUsing w hook ns ds.params fuel (inputNames extra ls) Γ body (some .bool))
            return .schema _ ⟨ds.params, Γ⟩ body.val
              (.universal head names ok.1 ok.2 u.property domains h valid) t
          else reject body.span "invalid claim dictionary inputs"
      else some (reject body.span "duplicate or constructor name in universal claim")

/-- After the original policy declines the application, supply the
nullary argument's proposed type to both children of the ordinary app rule. -/
def clauseHookKeys (fuel : Nat) (w : World) (hook : GroupExpressionHook w) : GroupExpressionHook w :=
  fun ns ps go ls Γ δ e hint group => hook ns ps go ls Γ δ e hint group <|> do
    guard (ls.all dictionaryInput)
    match (dependent := true) e with
    | ⟨span, .app f x⟩ =>
      let c ← nullaryInput w ns fuel ⟨span, .app f x⟩
      let [a, b] ← c.embed span ps | none
      return do
        let fn ← requireType f.span (.arr a b) (← go ls Γ δ f (some (.arr a b)) none)
        let arg ← requireType x.span a (← go ls Γ δ x (some a) none)
        return ⟨b, .app fn.term arg.term, .app fn.lowers arg.lowers⟩
    | ⟨_, .binop l op r⟩ =>
      let (s, c) ← observedInput w ns fuel l r <|> observedInput w ns fuel r l
      let [_, b] ← c.embed s ps | none
      -- Check the operator and both original operands individually. A
      -- joint solve of the partial application would lose the payload.
      let f : Surface.Expr := ⟨op.span, .ident ⟨op, []⟩⟩
      let a := b.arr (b.arr .bool)
      return do
        let fn ← requireType op.span a (← go ls Γ δ f (some a) none)
        let x ← requireType l.span b (← go ls Γ δ l (some b) none)
        let y ← requireType r.span b (← go ls Γ δ r (some b) none)
        return ⟨.bool, .app (.app fn.term x.term) y.term,
          .binop (.app (.app fn.lowers x.lowers) y.lowers)⟩
    | _ => none

/-- Keep the outer policy's priority, including refusals. When it
declines, recheck the operator and both operands at the inferred
carrier. No term from the signature view is executable. -/
def comparisonBody (w : World) (hook : GroupExpressionHook w) (ns : Namespace)
    (ps ls : List String) (Γ : Core.Ctx ps.length ls.length) (a : Core.Ty ps.length) :
    Nat → (e : Surface.Expr) → Check (Checked w ns ps ls Γ e.val .bool)
  | 0, e => reject e.span "comparison depth exhausted"
  | fuel+1, e => do
    let go := synthGroup w hook ns ps fuel
    if let some answer := hook ns ps go ls Γ (.empty Γ) e (some .bool) none then
      return ← requireType e.span .bool (← answer)
    let check := fun (x : Surface.Expr) (b : Core.Ty ps.length) =>
      (go ls Γ (.empty Γ) x (some b) none).bind (requireType x.span b)
    match (dependent := true) e with
    | ⟨_, .paren x⟩ =>
      let t ← comparisonBody w hook ns ps ls Γ a fuel x
      return ⟨t.term, .paren t.lowers⟩
    | ⟨_, .block x⟩ =>
      let t ← comparisonBody w hook ns ps ls Γ a fuel x
      return ⟨t.term, .block t.lowers⟩
    | ⟨_, .binop l op r⟩ =>
      let f ← check ⟨op.span, .ident ⟨op, []⟩⟩ (a.arr (a.arr .bool))
      let x ← check l a
      let y ← check r a
      return ⟨.app (.app f.term x.term) y.term, .binop (.app (.app f.lowers x.lowers) y.lowers)⟩
    | ⟨_, .app f x⟩ =>
      let fn ← check f (.arr a .bool)
      let arg ← check x a
      return ⟨.app fn.term arg.term, .app fn.lowers arg.lowers⟩
    | e => reject e.span "expected a binary comparison"

/-- Associate each comparison with its own position and canonical
operator. Only Boolean applications and transparent grouping intervene. -/
def ComparisonTree.sites {n d} (fuel : Nat) {m : Core.Linked claimSymbols n d} {b}
    (t : ComparisonTree m b) (e : Surface.Expr) :
    Option {xs : List (Surface.Span × Key × Core.Ty n) // xs.map Prod.snd = t.tests} :=
  match fuel with
  | 0 => none
  | k+1 =>
    match t with
    | .test (r := r) a .. => some ⟨[(e.span, r.sym.1, a)], rfl⟩
    | .op .. => some ⟨[], rfl⟩
    | .apply f x =>
      match e.val with
      | .paren u | .block u => sites k (.apply f x) u
      | .binop l sym r => sites k (.apply f x) ⟨e.span, operatorApp l sym r⟩
      | .app u v => do
        let left ← sites k f u
        let right ← sites k x v
        return ⟨left.val ++ right.val, by rw [List.map_append, left.property, right.property, tests]⟩
      | _ => none
termination_by structural fuel

/-- An expanded infix application can share a span with its left child.
Check the resolved operator and scope before forwarding a type hint.
The original policy retains priority, including explicit refusals. -/
def comparisonsHook (w : World) (hook : GroupExpressionHook w) (fuel : Nat) (ps locals : List String)
    (sites : List (Surface.Span × Key × Core.Ty ps.length)) : GroupExpressionHook w :=
  fun ns qs go ls Γ δ e hint group =>
    let original := fun _ : Unit => hook ns qs go ls Γ δ e hint group
    if same : ps = qs ∧ ls = locals then
      match sites.filter (fun site => site.1 == e.span) with
      | [] => original ()
      | [(_, k, a)] =>
        let atSite := do
          let u ← resolveComparison w ns ls fuel e
          let .app (.app (.global r) _) _ := u.val | none
          guard (r.1 == k && r.2.isSome)
        if atSite.isSome then some do
          let t ← comparisonBody w hook ns qs ls Γ (same.1 ▸ a) fuel e
          return ⟨.bool, t⟩
        else original ()
      | _ => some (reject e.span "overlapping comparison sites")
    else original ()

/-- Follow the right argument through applications and transparent grouping.
Match the resolved key again when passing a hint to the original checker. -/
def operandSpan : Surface.ExprNode → Surface.Span → Option Surface.Span
  | .ident _, s => some s
  | .app _ ⟨s, x⟩, _ | .paren ⟨s, x⟩, _ | .block ⟨s, x⟩, _ => operandSpan x s
  | _, _ => none

def predicateHook (w : World) (hook : GroupExpressionHook w) (ps : List String)
    (k : Key) (span : Surface.Span) (a : Core.Ty ps.length) : GroupExpressionHook w :=
  fun ns qs go ls Γ δ e hint group =>
    let original := fun h => hook ns qs go ls Γ δ e h group
    if e.span != span then original hint else
    let operand : Bool := match e.val with
      | .ident p => !(ls.contains p.root.val) &&
          ((ns.resolve p.root.span (components p)).toOption.map Subtype.val == some k)
      | _ => false
    if same : operand = true ∧ ps = qs then
      let b := same.2 ▸ a
      match hint with
      | some expected =>
        if expected = b then original hint else some (reject span "conflicting predicate argument type")
      | none =>
        some do
          let x ← requireType span b (← go ls Γ δ e (some b) group)
          return ⟨b, x⟩
    else original hint

def comparisonClaim? (fuel : Nat) (w : World) (hook : GroupExpressionHook w) (ns : Namespace)
    (e : Surface.Expr) : Option (Check (ClaimBody w ns e.val)) :=
  let check := fun ls (body : Surface.Expr) (scope : MatrixScope ns e.val ls body.val) => do
    let some c := inferComparisons w ns fuel ls body | do
      let span ← operandSpan body.val body.span
      let c ← inferQualifiedPredicate w ns fuel ls body
      some do
        let ⟨extra, h⟩ ← requireInputs body.span ((inputProposals c.matrix).map List.eraseDups)
        if ok : validInputs extra ls then
          let forward := predicateHook w hook c.domains.params c.operand span c.carrier
          let t ← requireType body.span .bool (← synthUsing w forward ns c.domains.params fuel
            (inputNames extra ls) (inputCtx c.domains.ctx extra) body (some .bool))
          return ClaimBody.schema _ _ body.val (.predicate c scope h ok) t
        else reject body.span "invalid predicate dictionary inputs"
    some do
      let ⟨extra, h⟩ ← requireInputs body.span ((inputProposals c.matrix).map List.eraseDups)
      if ok : validInputs extra ls then
        let some sites := c.tree.sites fuel body | reject body.span "unsupported comparison context"
        let forward := comparisonsHook w hook fuel c.domains.params (inputNames extra ls) sites.val
        let t ← requireType body.span .bool (← synthUsing w forward ns c.domains.params fuel
          (inputNames extra ls) (inputCtx c.domains.ctx extra) body (some .bool))
        return ClaimBody.schema _ _ body.val (.comparisons c scope h ok) t
      else reject body.span "invalid comparison dictionary inputs"
  match head : leadingUniversal e.val with
  | none => check [] e .closed
  | some (bs, body) =>
    match names : universalNames bs with
    | none => none
    | some ls =>
      if ok : ls.Nodup ∧ ∀ x ∈ ls, ns.constructorAt [x] = none then
        check ls body (.universal head names ok.1 ok.2)
      else none

def closeClaimKeys (fuel : Nat) (w : World) (hook : GroupExpressionHook w)
    (ns : Namespace) (kind : Surface.ClaimKind) (e : Surface.Expr) : Check (ClaimBody w ns e.val) := do
  let ps := annotationParams e.val
  if !ps.isEmpty then
    let t ← checkBodyGroup fuel w hook ns ⟨ps, .bool⟩ e
    return .schema [] ⟨ps, Fin.elim0⟩ e.val .rigid t
  unless kind matches .assertion do
    if let some result := universalClaimKeys? fuel w hook ns e.val then return ← result
    let cs := clauses w ns fuel e.val e.span
    let params := clauseNames cs
    if !params.isEmpty then
      if distinct : params.Nodup then
        let ⟨extra, h⟩ ← requireInputs e.span (clauseExtras cs params)
        if valid : validInputs extra [] then
          let Γ := inputCtx (ls := []) Fin.elim0 extra
          let t ← requireType e.span .bool (← synthUsing w (clauseHookKeys fuel w hook)
            ns params fuel (inputNames extra []) Γ e (some .bool))
          return .schema _ ⟨params, Γ⟩ e.val (.compound rfl rfl distinct h valid) t
        else reject e.span "invalid claim dictionary inputs"
      else reject e.span "overlapping polymorphic claim scopes"
    if let some result := comparisonClaim? fuel w hook ns e then return ← result
  return .concrete (← checkBodyGroup fuel w hook ns ⟨[], .bool⟩ e)

/-- A proposed private binder must occur in the actual checked term.
Untrusted signature hints cannot add unused premises to an obligation. -/
def checkClaimKeys (fuel : Nat) (w : World) (hook : GroupExpressionHook w)
    (ns : Namespace) (kind : Surface.ClaimKind) (e : Surface.Expr) : Check (ClaimBody w ns e.val) := do
  let t ← closeClaimKeys fuel w hook ns kind e
  if t.usesInputs then return t
  else reject e.span "unused claim dictionary input"

def clauseHook (fuel : Nat) (w : World) (hook : ExpressionHook w) : ExpressionHook w :=
  fun ns ps go ls Γ e hint =>
    clauseHookKeys fuel w hook.withoutKeys.withoutGroup ns ps
      (fun xs ctx _ t h _ => go xs ctx t h) ls Γ (.empty Γ) e hint none

def universalClaim? (fuel : Nat) (w : World) (hook : ExpressionHook w) :=
  universalClaimKeys? fuel w hook.withoutKeys.withoutGroup

def checkClaimWith (fuel : Nat) (w : World) (hook : ExpressionHook w) :=
  checkClaimKeys fuel w hook.withoutKeys.withoutGroup

def compileWith (fuel : Nat) (w : World) (hooks : Hooks w.rules w.types) :
    (jobs : List Job) → Check (Σ v, Code w jobs v)
  | [] => .ok ⟨w, .done w⟩
  | .install s d p :: jobs => do
    let recur := fun ps => synthGroup w (hooks.runGroup w rfl rfl) s.visible ps fuel
    let some result := hooks.runInstallKeys w rfl rfl s d p recur
      | reject d.span "planned declaration has no typed installer"
    let i ← result
    if ok : p.provided s w i.world then
      let ⟨v, rest⟩ ← compileWith fuel i.world (hooks.forward i.extension) jobs
      return ⟨v, .install i ok rest⟩
    else if !p.providedValues s w i.world then
      reject d.span "adapter failed to supply a fresh symbol at its declared signature"
    else if !p.providedFamilies s w i.world then
      reject d.span "missing, conflicting or incorrectly typed numeric family"
    else reject d.span "alias has no preceding or newly published canonical value"
  | .definition k ns spec e :: jobs =>
    if family : (w.familyAt k).isSome then reject e.span s!"duplicate numeric family identity {repr k}"
    else match h : w.lookup k with
    | some _ => reject e.span s!"duplicate global identity {repr k}"
    | none =>
      let checked := checkDefinitionKeys (some k) fuel w (hooks.runGroup w rfl rfl) (hooks.propose w rfl rfl) ns e spec
      checked.bind fun d => do
        let group := Shape.exportKey w ns spec e d.sig
        if spec.isNone && !TupleShape.clear d.sig.result && group.isNone then
          reject e.span "unknown tuple grouping for inferred definition"
        let ⟨v, rest⟩ ← compileWith fuel (w.extend k d.sig.scheme d.body.term group) hooks jobs
        return ⟨v, .defn d.sig d.body d.agrees ⟨h, by simpa using family⟩ rest⟩
  | .claim _ ns kind e :: jobs =>
    (checkClaimKeys fuel w (hooks.runGroup w rfl rfl) ns kind e).bind fun t => do
      let ⟨v, rest⟩ ← compileWith fuel w hooks jobs
      return ⟨v, .claim t rest⟩

def checkDefinition (fuel : Nat) (w : World) :=
  checkDefinitionWith fuel w (({} : Hooks w.rules w.types).expression w rfl rfl)

def compile (fuel : Nat) (w : World) := compileWith fuel w {}

end Silmaril.Logic.Lem.Elaboration
