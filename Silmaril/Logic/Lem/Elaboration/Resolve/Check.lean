module

public import Silmaril.Logic.Lem.Elaboration.Resolve.Thms

/-! # Resolve the implicit fragment before inferring global instances -/

@[expose] public section
namespace Silmaril.Logic.Lem.Elaboration
open Core

/-- Only actual source components can be reserved by an adapter.
The tail of a flat tuple introduces no new source occurrence. -/
def resolveTuple {w : World} {ns : Namespace} {ls : List String}
    (go : (e : Surface.Expr) → Option {u // Resolved w ns ls e.val u})
    (l r : Surface.Expr) (xs : List Surface.Expr) :
    Option {u // Resolved w ns ls (.tuple (l :: r :: xs)) u} :=
  (go l).bind fun ⟨_, hl⟩ => match xs with
  | [] => do
    let ⟨_, hr⟩ ← go r
    return ⟨_, .pair hl hr⟩
  | x :: rest => do
    let ⟨_, hr⟩ ← resolveTuple go r x rest
    return ⟨_, .tuple hl hr⟩

/-- Suffixes of a literal are intrinsic list constructors. Only the
original elements can contain occurrences reserved by the policy. -/
def resolveList {w : World} {ns : Namespace} {ls : List String}
    (go : (e : Surface.Expr) → Option {u // Resolved w ns ls e.val u}) :
    (xs : List Surface.Expr) → Option {u // Resolved w ns ls (.list xs) u}
  | [] => some ⟨_, .nil⟩
  | h :: ts => do
    let ⟨_, hh⟩ ← go h
    let ⟨_, ht⟩ ← resolveList go ts
    return ⟨_, .list hh ht⟩

/-- Decline syntax requiring annotations, a specialized adapter, or a
diagnostic from the ordinary checker. This pass never guesses a symbol. -/
def resolveExpr (w : World) (ns : Namespace) :
    Nat → (ls : List String) → (e : Surface.Expr) → Option {u // Resolved w ns ls e.val u}
  | 0, _, _ => none
  | k+1, ls, ⟨span, node⟩ =>
    if w.rules.any (fun r => r.reserved ns node) then none else
    let go := resolveExpr w ns k ls
    match node with
    | .ident p =>
      match hl : ls.finIdxOf? p.root.val with
      | some i => if hp : p.rest = [] then some ⟨.var i, .var hp hl⟩ else none
      | none => do
        let ⟨key, hk⟩ ← (ns.resolve p.root.span (components p)).toOption
        match h : w.lookup key with
        | none => none
        | some ⟨_, c⟩ => some ⟨.global c, .global c hl hk h⟩
    | .lit (.bool b) => some ⟨.bool b, .bool⟩
    | .paren e => do
      let ⟨u, h⟩ ← go e
      return ⟨u, .paren h⟩
    | .block e => do
      let ⟨u, h⟩ ← go e
      return ⟨u, .block h⟩
    | .app f x => do
      let ⟨u, h⟩ ← go f
      let ⟨v, g⟩ ← go x
      return ⟨.app u v, .app h g⟩
    | .binop l op r => do
      let ⟨u, h⟩ ← go ⟨span, operatorApp l op r⟩
      return ⟨u, .binop h⟩
    | .cons l r => do
      let ⟨u, h⟩ ← go ⟨span, operatorApp l ⟨l.span, "::"⟩ r⟩
      return ⟨u, .cons h⟩
    | .lambda (p :: rest) e =>
      if hd : distinct (p :: rest) then
        match hp : simple p with
        | some (x, none) =>
          if hc : ns.constructorAt [x.val] = none then do
            let ⟨u, hu⟩ ← resolveExpr w ns k (x.val :: ls) (curry rest e)
            return ⟨.lam u, .lam hd hp hc hu⟩
          else none
        | _ => none
      else none
    | .letIn b e =>
      match hb : bindingRhs b with
      | none => none
      | some (x, rhs) =>
        if hc : ns.constructorAt [x.val] = none then do
          let ⟨u, hu⟩ ← go rhs
          let ⟨v, hv⟩ ← resolveExpr w ns k (x.val :: ls) e
          return ⟨.letIn u v, .letIn hb hc hu hv⟩
        else none
    | .ite c t f => do
      let ⟨_, hc⟩ ← go c
      let ⟨_, ht⟩ ← go t
      let ⟨_, hf⟩ ← go f
      return ⟨_, .ite hc ht hf⟩
    | .tuple (l :: r :: xs) => resolveTuple go l r xs
    | .list xs => resolveList go xs
    | _ => none

variable {w : World} {ns : Namespace} {ps ls : List String} {e : Surface.ExprNode}

/-- Preserve the explicit checker and its canonical empty instances for
subtrees in which there are no type arguments or lambda domains to solve. -/
def implicitTypes {F : Fragment} {d : Nat} : Inference.Expr F d → Bool
  | .var _ | .bool _ => false
  | .global (s := s) _ => s.arity != 0
  | .lam _ => true
  | .app f x => implicitTypes f || implicitTypes x

def inferredMono {F : Fragment} {n d} (Γ : Ctx n d) (e : Inference.Expr F d) :
    Option (Ty n) := do
  let p ← Inference.infer Γ e
  guard p.residuals.isEmpty
  return Inference.Pattern.decode Ty.param (fun _ => .bool) p.type

/-- A registered inline definition can constrain surrounding parameters
even when a hook owns its elaboration. Consult only declared types for
this proposal. No lowering from the temporary world can escape. -/
def parameterHint (w : World) (ns : Namespace) (fuel : Nat) (ls : List String)
    {n} (Γ : Ctx n ls.length) (e : Surface.Expr) : Option (Ty n) := do
  inferredMono Γ (← resolveExpr w.signatures ns fuel ls e).val

/-- A local let shares one type across the RHS and every use in the
continuation. Read that domain from the jointly solved constraints.
Neither the temporary symbols nor the reconstructed term can escape. -/
def localHint (w : World) (ns : Namespace) (fuel : Nat) (ls : List String)
    {n} (Γ : Ctx n ls.length) (e : Surface.Expr) (hint : Option (Ty n)) : Option (Ty n) := do
  let u ← resolveExpr w.signatures ns fuel ls e
  let r ← Inference.infer Γ u.val hint
  guard r.residuals.isEmpty
  let .app (.lam a _) _ := r.link Ty.param (fun _ => .bool) | none
  return a

/-- Solve at a rigid instance, or infer a monotype when no variables remain. -/
def checkResolved (Γ : Ctx ps.length ls.length) (u : {u // Resolved w ns ls e u})
    (hint : Option (Ty ps.length)) : Option (Synth w ns ps ls Γ e) := do
  let a ← hint <|> inferredMono Γ u.val
  match ok : Inference.check Γ u.val a with
  | none => none
  | some t => some ⟨a, t, (u.property.checked ok).1⟩

/-- In a mixed application, constrain the inferred head by the monotype
of a checked argument. Reserve variable zero for the result. The caller
checks the proposed arrow again, including every hidden instance. -/
def appliedType {F : Fragment} {n d} (Γ : Ctx n d) (f : Inference.Expr F d)
    (a : Ty n) (hint : Option (Ty n)) : Option (Ty n) := do
  let rigid := Inference.Pattern.encode Inference.Pattern.rigid (n := n)
  let g := Inference.generate (fun i => rigid (Γ i)) 1 f
  let b := (hint.map rigid).getD (.var 0)
  let μ ← Inference.solve ((g.type, Inference.Pattern.arrow (rigid a) b) :: g.constraints)
  let cod := b.subst μ
  guard cod.vars.isEmpty
  return Inference.Pattern.decode Ty.param (fun _ => .bool) cod

/-- Conversely the expected result can determine the entire argument,
including overloaded components which cannot synthesize a type alone. -/
def argumentType {F : Fragment} {n d} (Γ : Ctx n d) (f : Inference.Expr F d)
    (b : Ty n) : Option (Ty n) := do
  let rigid := Inference.Pattern.encode Inference.Pattern.rigid (n := n)
  let g := Inference.generate (fun i => rigid (Γ i)) 1 f
  let μ ← Inference.solve ((g.type, Inference.Pattern.arrow (.var 0) (rigid b)) :: g.constraints)
  guard (μ 0).vars.isEmpty
  return Inference.Pattern.decode Ty.param (fun _ => .bool) (μ 0)

/-- The synthetic names cannot occur in source type annotations. The
indices and their order are those of the solver's result scheme. -/
def inferredNames (n : Nat) : List String := (List.range n).map fun i => "#" ++ toString i

def asSignature (ps : List String) (s : Scheme) (h : s.arity = ps.length) :
    {sig : Signature // sig.scheme = s} :=
  match s, h with
  | ⟨_, a⟩, rfl => ⟨⟨ps, a⟩, rfl⟩

structure Generalized (w : World) (ns : Namespace) (e : Surface.ExprNode) where
  sig : Signature
  body : Checked w ns sig.params [] Fin.elim0 e sig.result
  principal : Principal w ns e sig.scheme body.term

def generalizeResolved (span : Surface.Span) (u : {u // Resolved w ns [] e u}) :
    Check (Generalized w ns e) :=
  match ok : Inference.generalize u.val with
  | none =>
    if (Inference.infer (n := 0) Fin.elim0 u.val).isSome then
      reject span "ambiguous hidden type in inferred definition"
    else reject span "inconsistent type constraints in inferred definition"
  | some ⟨s, t⟩ =>
    let sig := asSignature (inferredNames s.arity) s (by simp [inferredNames])
    let b : {b : Body w.frag s // Principal w ns e s b} := ⟨t, u.property.principal ok⟩
    let x : {b : Body w.frag sig.val.scheme // Principal w ns e sig.val.scheme b} :=
      sig.property.symm ▸ b
    .ok ⟨sig.val, ⟨x.val, x.property.1.lowers x.val.erase_typed rfl⟩, x.property⟩

end Silmaril.Logic.Lem.Elaboration
