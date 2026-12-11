module

public import Silmaril.Logic.Lem.Classes.Adapter.Dispatch
public import Silmaril.Logic.Lem.Classes.Grouping.Defs
public import Silmaril.Logic.Lem.Classes.Link.Thms
public import Silmaril.Logic.Lem.Elaboration.Expression.Check
public import Silmaril.Logic.Lem.Directives.Linker.Expression
public import Silmaril.Logic.Lem.Sugar.Sets.Head

/-! # Lower an overload without exposing dictionary arguments in Lem syntax -/

@[expose] public section
namespace Silmaril.Logic.Lem.Classes.Adapter
open Core Indreln.Binders
open Elaboration (World Key Namespace Check reject)

def usesOverload {F : Fragment} : {d : Nat} → Inference.Expr (source F) d → Bool
  | _, .global u => Link.tagged ⟨_, u⟩
  | _, .app f x => usesOverload f || usesOverload x
  | _, .lam e => usesOverload e
  | _, _ => false

/-- The fast, annotation-free path has already erased tuple boundaries.
Use it only when the grouping of every dictionary goal is recoverable. -/
def clearUse {F : Fragment} {s : Scheme} {n : Nat} (u : Symbol F s) (σ : Fin s.arity → Ty n) : Bool :=
  u.needs.all fun p => Grouping.clear (σ p.param)

/-- A formal product domain can itself collide after specialization,
even if the individual dictionary parameter is just a binary pair.
Abstract obligations use the supplied locals and select no factory. -/
def clearCall {F : Fragment} {s : Scheme} {n : Nat} (u : Symbol F s) (σ : Fin s.arity → Ty n) : Bool :=
  u.needs.isEmpty || (clearUse u σ &&
    (Grouping.clear (s.body.subst σ) || u.needs.all (fun r => isParam (σ r.param))))

def clearUses {F : Fragment} {n : Nat} :
    {d : Nat} → {Γ : Ctx n d} → {a : Ty n} → Term (source F) Γ a → Bool
  | _, _, _, .global r => clearCall r.sym r.args
  | _, _, _, .lam t => clearUses t
  | _, _, _, .app f x => clearUses f && clearUses x
  | _, _, _, _ => true

def requireClear (span : Surface.Span) (clear : Bool) : Check (PLift (clear = true)) :=
  if h : clear then .ok ⟨h⟩ else reject span "overload needs the source tuple grouping"

def keep {n d : Nat} (Γ : Ctx n d) : Ren Γ Γ := fun i => ⟨i, rfl⟩

/-- A dictionary local identifies the class and parameter even when
two interfaces have identical Core carriers. This prefix is outside
the source identifier grammar. Byte lengths delimit components
even when a spelling contains punctuation. The fold reduces in the kernel. -/
def dictionaryName {n : Nat} (p : Requirement n) : String :=
  let path := p.cls.path.foldr (fun x acc => toString x.utf8ByteSize ++ ":" ++ x ++ acc) ""
  "#dictionary:" ++ path ++ ":" ++ toString p.param.val

def dictionaries {n : Nat} (ls : List String) (Γ : Ctx n ls.length) : Bindings Γ := fun p => do
  let i ← ls.finIdxOf? (dictionaryName p)
  if h : Γ i = p.goal.dict then some ⟨i, h⟩ else none

def Expression (w : World) (ctx : Context) (ns : Namespace) (ps ls : List String)
    (Γ : Ctx ps.length ls.length) (e : Surface.ExprNode) (a : Ty ps.length) (out : Term w.frag Γ a) : Prop :=
  ∃ (rs : List (Entry w.frag)) (t : Term (source w.frag) Γ a),
    Installed w ctx.factories rs ∧
    Elaboration.Resolved (Link.view w (ctx.names w)) ns ls e (Inference.forget t.erase) ∧
    clearUses t ∧ Translates w.data rs (keep Γ) (dictionaries ls Γ) t out

variable (w : World) (ctx : Context) (ns : Namespace) (ps ls : List String)
    (Γ : Ctx ps.length ls.length) (e : Surface.Expr)

abbrev Checked := Σ a, {out : Term w.frag Γ a // Expression w ctx ns ps ls Γ e.val a out}

/-- The common resolver fixes canonical names. Use the ordinary expected
type before inserting dictionaries, including under local binders. -/
def tryExpr (depth : Nat)
    (u : {u // Elaboration.Resolved (Link.view w (ctx.names w)) ns ls e.val u})
    (hint : Option (Ty ps.length)) : Check (Option (Checked w ctx ns ps ls Γ e)) := do
  -- A compound term may also apply an ordinary grouped function.
  -- Let the enclosing checker transmit its original domain to the child.
  if !(e.val matches .ident _) && Elaboration.groupedGlobal u.val then return none
  let some ⟨rs, hr⟩ := load w ctx.factories | reject e.span "invalid class instance table"
  let a ← match hint with
    | some a => pure a
    | none => do
      let some p := Inference.infer Γ u.val | reject e.span "inconsistent overloaded application"
      unless p.residuals.isEmpty do reject e.span "ambiguous overloaded application"
      pure (Inference.Pattern.decode Ty.param (fun _ => .bool) p.type)
  match h : Inference.check Γ u.val a with
  | none =>
    -- An enclosing logical comparison may know an operand type which
    -- does not occur in the Boolean result. Defer only unresolved
    -- compound nodes, never an inconsistent constraint or missing leaf.
    if (e.val matches .binop .. | .app .. | .paren .. | .block ..) &&
        (Inference.infer Γ u.val (some a)).any (fun p => !p.residuals.isEmpty) then
      return none
    else reject e.span "ambiguous or ill-typed overloaded expression"
  | some t =>
    if hc : clearUses t then
      let B : Backend w.frag := ⟨w.data, rs, depth⟩
      match ht : B.translate (keep Γ) (dictionaries ls Γ) t with
      | none => reject e.span "missing dictionary or exhausted class search"
      | some result =>
        have he := ((Inference.check_eq_some_iff t).mp h).1
        return some ⟨a, result, rs, t, hr, he.symm ▸ u.property, hc, B.translate_sound ht⟩
    else return none

def checkExpr (depth : Nat)
    (u : {u // Elaboration.Resolved (Link.view w (ctx.names w)) ns ls e.val u})
    (hint : Option (Ty ps.length)) : Check (Checked w ctx ns ps ls Γ e) := do
  let some hit ← tryExpr w ctx ns ps ls Γ e depth u hint
    | reject e.span "overload needs the source tuple grouping"
  return hit

/-- Ordinary and overloaded schemes remain available for inference
when another component reserves a name, for example an inline Boolean
operator. No derivation from this view may justify an original child. -/
def hintWorld (w : World) (ctx : Context) : World :=
  Directives.Linker.ordinaryWorld (Link.view w (ctx.names w))

/-- Type information for a mixed application. Unhandled children receive
fresh variables. This pass generates no terms or typing certificates. -/
structure Hints (n : Nat) where
  next : Nat
  type : Inference.Pattern n
  equations : Inference.Equations (@Inference.Head.arity n)
  hasOverload : Bool

/-- Keep the nearest lambda binder in the same solver scope as its body.
Bound types may contain fresh variables, unlike the rigid outer context. -/
def hintsIn (w : World) (ctx : Context) (ns : Namespace) (ps ls : List String)
    (Γ : Fin ls.length → Inference.Pattern ps.length)
    (fuel start : Nat) (e : Surface.Expr) : Hints ps.length :=
  let unknown := Hints.mk (start+1) (.var start) [] (e.val matches .lit (.num ..))
  match fuel with
  | 0 => unknown
  | depth+1 =>
    let rigid := Inference.Pattern.encode Inference.Pattern.rigid (n := ps.length)
    let go := hintsIn w ctx ns ps ls Γ depth
    match Elaboration.resolveExpr (hintWorld w ctx) ns fuel ls e with
    | some u =>
      let g := Inference.generate Γ start u.val
      ⟨g.next, g.type, g.constraints, usesOverload u.val⟩
    | none =>
      match e.val with
      | .app f x =>
        let l := go (start+1) f
        let r := go l.next x
        ⟨r.next, .var start, (l.type, Inference.Pattern.arrow r.type (.var start)) ::
          (l.equations ++ r.equations), l.hasOverload || r.hasOverload⟩
      | .list xs | .set xs =>
        let isSet := e.val matches .set _
        if isSet && ns.typeAt ["set"] != some Sugar.Sets.head then unknown else
        -- Share one fresh element variable across this literal. A rigid
        -- element in either operand can constrain all the others.
        let elem : Inference.Pattern ps.length := .var start
        let ty : Inference.Pattern ps.length :=
          if isSet then .con (.named Sugar.Sets.head Fin.elim0) (fun _ => elem)
          else .con .list (fun _ => elem)
        let init : Hints ps.length := ⟨start+1, ty, [], false⟩
        xs.foldl (fun acc x =>
          let h := go acc.next x
          { acc with next := h.next, equations := (elem, h.type) :: h.equations ++ acc.equations,
                     hasOverload := acc.hasOverload || h.hasOverload }) init
      | .binop a op b => go start ⟨e.span, Elaboration.operatorApp a op b⟩
      | .cons a b => go start ⟨e.span, Elaboration.operatorApp a ⟨a.span, "::"⟩ b⟩
      | .paren x | .block x => go start x
      | .typed _ t =>
        match Elaboration.lowerTypeIn ns ps fuel t with
        | .ok a => ⟨start, rigid a.val, [], false⟩
        | .error _ => unknown
      | .lambda (p :: rest) body =>
        match Elaboration.simple p with
        | none => unknown
        | some (x, ann) =>
          if (ns.constructorAt [x.val]).isSome then unknown else
          let domain := ann.bind fun t => (Elaboration.lowerTypeIn ns ps fuel t).toOption.map Subtype.val
          let a := (domain.map rigid).getD (.var start)
          let b := hintsIn w ctx ns ps (x.val :: ls) (Fin.cases a Γ) depth (start+1)
            (Elaboration.curry rest body)
          ⟨b.next, Inference.Pattern.arrow a b.type, b.equations, b.hasOverload⟩
      | .tuple (x :: y :: xs) =>
        -- Only the right-associated carrier is used in the solve.
        -- Grouping is checked on the original operand before installation.
        let pair := fun (e : Surface.Expr) (r : Hints ps.length) =>
          let l := go r.next e
          let ty := .con .prod (Fin.cases l.type fun _ => r.type)
          Hints.mk l.next ty (l.equations ++ r.equations) (l.hasOverload || r.hasOverload)
        let es := x :: y :: xs
        es.dropLast.foldr pair (go start (es.getLast (by simp [es])))
      | _ => unknown

def hints (w : World) (ctx : Context) (ns : Namespace) (ps ls : List String) (Γ : Ctx ps.length ls.length)
    (fuel start : Nat) (e : Surface.Expr) : Hints ps.length :=
  hintsIn w ctx ns ps ls (fun i => Inference.Pattern.encode Inference.Pattern.rigid (Γ i)) fuel start e

/-- An ordinary callee of a qualified argument must also agree with
its grouping. Passing only the inferred Core type to the two children
loses this condition when, for example, the argument is a triple. -/
def DomainAgrees (δ : Elaboration.Shape.Locals Γ) (f x : Surface.ExprNode) (a : Ty ps.length) : Prop :=
  let group := Elaboration.Shape.Grouping (Link.view w (ctx.names w)) ns ps ls Γ δ
  TupleShape.clear a ∨ ∃ (k : TupleShape.Key a) (b : Ty ps.length), group x k.val ∧ group f (.arr k.val b)

def checkDomain (fuel : Nat) (δ : Elaboration.Shape.Locals Γ) (f x : Surface.Expr) (a b : Ty ps.length) :
    Check (PLift (DomainAgrees w ctx ns ps ls Γ δ f.val x.val a)) := do
  if h : TupleShape.clear a then return ⟨.inl h⟩
  let v := Link.view w (ctx.names w)
  let read := Elaboration.Shape.readNode v ns ps ls Γ δ fuel
  let some ⟨k, hk⟩ := read x.val a | reject x.span "unknown tuple grouping in mixed application"
  if let some ⟨fn, hf⟩ := read f.val (.arr a b) then
    match eq : fn.val with
    | .arr d r =>
      if same : d = k.val then
        have head : Elaboration.Shape.Grouping v ns ps ls Γ δ f.val fn.val := hf
        return ⟨.inr ⟨k, r, hk, same ▸ eq ▸ head⟩⟩
      else reject x.span "conflicting tuple grouping in mixed application"
    | _ => reject f.span "expected grouped arrow"
  else
    let some ⟨out, hf⟩ := Elaboration.Shape.spine v ns ps ls Γ δ read b fuel f.val [k.val]
      | reject f.span "incompatible or unknown tuple grouping in mixed application"
    return ⟨.inr ⟨k, out.val, hk, hf⟩⟩

/-- The application shares a single argument and result type across both
sets of constraints. Variable zero is reserved for an absent result. -/
def Hints.problem {n} (l r : Hints n) (b : Inference.Pattern n) :
    Inference.Equations (@Inference.Head.arity n) :=
  (l.type, Inference.Pattern.arrow r.type b) :: (l.equations ++ r.equations)

/-- Return a rigid arrow only when no metavariable in it remains open. -/
def Hints.solveArrow {n} (l r : Hints n) (b : Inference.Pattern n) : Option (Ty n × Ty n) := do
  let μ ← Inference.solve (l.problem r b)
  let fn := l.type.subst μ
  guard fn.vars.isEmpty
  let .arr dom cod := Inference.Pattern.decode Ty.param (fun _ => .bool) fn | none
  return (dom, cod)

/-- A function operand can need a type from a later argument. Stop
at the binder so the hint pass cannot confuse inner and outer scopes. -/
def patternLambdaOperand : Surface.ExprNode → Bool
  | .lambda ps _ => ps.any fun p => (Elaboration.simple p).isNone
  | .paren ⟨_, e⟩ | .block ⟨_, e⟩ => patternLambdaOperand e
  | .app ⟨_, f⟩ ⟨_, x⟩ => patternLambdaOperand f || patternLambdaOperand x
  | _ => false

/-- An expected result may be the only constraint on a parameter of a
partially applied ordinary function inside a larger expression. -/
def mixedArrow (ctx : Context) (fuel : Nat) (f x : Surface.Expr)
    (hint : Option (Ty ps.length)) : Option (Ty ps.length × Ty ps.length) := do
  let l := hints w ctx ns ps ls Γ fuel 1 f
  let r := hints w ctx ns ps ls Γ fuel l.next x
  let overload := l.hasOverload || r.hasOverload
  -- Keep an already rigid head at its original arrow. Reconstructing
  -- a nominal argument vector can introduce a non-reducing cast.
  unless overload || (patternLambdaOperand (.app f x) && !l.type.vars.isEmpty) do
    -- Leave determined ordinary applications to the usual source policy.
    guard (hint.isSome && f.val matches .app .. | .paren .. | .block ..)
    let μ ← Inference.solve (l.problem r (.var 0))
    guard (!(μ 0).vars.isEmpty)
  let b := (hint.map (Inference.Pattern.encode Inference.Pattern.rigid)).getD (.var 0)
  let (dom, cod) ← l.solveArrow r b
  guard (overload || (TupleShape.clear dom && TupleShape.clear cod))
  return (dom, cod)

/-- Bidirectional hints for literals occurring on either side of an
operator or under a nested application. Both original children must
check at the resulting rigid types. -/
def mixedApp (ctx : Context) (go : Elaboration.Recur w ns ps) (fuel : Nat) (f x : Surface.Expr)
    (hint : Option (Ty ps.length)) (δ : Elaboration.Shape.Locals Γ := .empty Γ) :
    Option (Check (Elaboration.Synth w ns ps ls Γ (.app f x))) := do
  let (dom, cod) ← mixedArrow w ns ps ls Γ ctx fuel f x hint
  return do
    let head ← Elaboration.requireType f.span (.arr dom cod) (← go ls Γ f (some (.arr dom cod)))
    let arg ← Elaboration.requireType x.span dom (← go ls Γ x (some dom))
    let _ ← checkDomain w ctx ns ps ls Γ fuel δ f x dom cod
    return ⟨cod, .app head.term arg.term, .app head.lowers arg.lowers⟩

/-- Pass through mixed arguments checked by other adapters. The ordinary
application rule combines the resulting child proof with the overload. -/
def expressionWith {policy : Elaboration.Rules} (hr : w.rules = some policy)
    (accept : ∀ (e : Surface.ExprNode) a t, Expression w ctx ns ps ls Γ e a t →
      policy.expression w.frame ns ps ls Γ e a t)
    (go : Elaboration.Recur w ns ps) (fuel : Nat) (hint : Option (Ty ps.length))
    (δ : Elaboration.Shape.Locals Γ := .empty Γ) :
    Option (Check (Elaboration.Synth w ns ps ls Γ e.val)) :=
  let lookup := Elaboration.resolveExpr (Link.view w (ctx.names w)) ns fuel ls
  match lookup e with
  | some u =>
    if usesOverload u.val then
      match tryExpr w ctx ns ps ls Γ e fuel u hint with
      | .error err => some (.error err)
      | .ok (some ⟨a, t, ht⟩) => some (.ok ⟨a, Elaboration.Checked.adapt t hr (accept _ _ _ ht)⟩)
      | .ok none =>
        match e with
        | ⟨span, .ident _⟩ => some (reject span "overload needs the source tuple grouping")
        | ⟨_, .app f x⟩ => mixedApp w ns ps ls Γ ctx go fuel f x hint δ
        | _ => none
    else none
  | none =>
    match e with
    | ⟨span, .ident p⟩ =>
      if overloaded ns (Elaboration.components p) then
        some (reject span "overloaded symbol is unavailable")
      else none
    | ⟨span, .app f x⟩ => do
      if let some result := mixedApp w ns ps ls Γ ctx go fuel f x hint δ then return result
      let u ← lookup f
      guard (usesOverload u.val)
      return do
        let ⟨a, arg, ha⟩ ← go ls Γ x none
        let some b := Elaboration.appliedType Γ u.val a hint
          | reject span "cannot determine overloaded head type"
        let ⟨ty, fn, hf⟩ ← checkExpr w ctx ns ps ls Γ f fuel u (some (.arr a b))
        if eq : ty = .arr a b then
          let head := eq ▸ Elaboration.Checked.adapt fn hr (accept _ _ _ hf)
          let _ ← checkDomain w ctx ns ps ls Γ fuel δ f x a b
          return ⟨b, .app head.term arg, .app head.lowers ha⟩
        else reject span "unexpected overloaded head type"
    | _ => none

end Silmaril.Logic.Lem.Classes.Adapter
