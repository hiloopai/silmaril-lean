module

public import Silmaril.Logic.Lem.Standard.Views

/-! # Unsigned functions that consume a qualified computation -/

@[expose] public section
namespace Silmaril.Logic.Lem.Standard.LocalMatch

open Core Elaboration Pattern.Linker.Constraints
open Classes.Adapter (Inventory)
open Inference.Pattern (arrow)

variable {w : World} {obs : @Pattern.Observations w.types}
    (R : @Pattern.Resolver w.types obs _ w.runtime 0) (ns : Namespace)

/-- The curried interface must mention every unresolved type variable,
including those allocated in a row or a global instantiation. -/
structure General (st : Pattern.Linker.Constraints.Shape 0) where
  subst : Inference.Subst (@Inference.Head.arity 0)
  principal : Inference.Principal subst st.equations
  visible : ∀ i < st.next, ∀ x ∈ (subst i).vars, x ∈ (subst 0).vars

def general (st : Pattern.Linker.Constraints.Shape 0) : Option (General st) := do
  let ⟨μ, h⟩ ← (Inference.solve st.equations).attach
  if ok : ∀ i ∈ List.range st.next, ∀ x ∈ (μ i).vars, x ∈ (μ 0).vars then
    return ⟨μ, Inference.solve_principal h, fun i hi => ok i (List.mem_range.mpr hi)⟩
  else none

/-- The fallback in `quantify` is unreachable on every allocated type. -/
theorem General.represented {st} (s : General st) {i x} (hi : i < st.next) (hx : x ∈ (s.subst i).vars) :
    let xs := Inference.Pattern.parameters (s.subst 0)
    ∃ j, Inference.Pattern.quantify xs x = .param j := by
  have h : x ∈ Inference.Pattern.parameters (s.subst 0) := List.mem_eraseDups.mpr (s.visible i hi x hx)
  exact ⟨_, dite_eq_left (List.idxOf_lt_length_iff.mpr h)⟩

/-- Slot zero is the exported arrow. Every use of a formal shares its type. -/
def interfaceOf (ps : List Surface.Pattern) : Collect 0 (Bindings 0 × TypeExpr 0) := do
  let (ts, ls) ← arguments (ps.map (visitWith R ns true []))
  guard (ls.map Prod.fst).Nodup
  let t ← fresh
  unify (.var 0) (ts.foldr arrow t)
  return (ls, t)

/-- Solve a conditional containing a local product let even when
another ordinary let binds its condition's input. -/
def conditionalLet : Surface.ExprNode → Bool
  | .letIn _ e => conditionalLet e.val
  | .ite _ a b => [a,b].any (fun u => u.val matches .letIn ⟨.value ⟨_, .tuple _⟩, _, _⟩ _)
  | _ => false

def proposeLet (fields : Datatype.Adapter.Prepared) (rhs : Surface.Expr) : Option Scheme := do
  let (ps, body) := Annotation.formals rhs.val
  guard (!ps.isEmpty && conditionalLet body)
  let collect : Collect 0 Unit := do
    let (ls, t) ← interfaceOf R ns ps
    arm R ns fields (4 * rhs.span.stop.offset + 1) ls ⟨rhs.span, body⟩ t
  let sol ← general (← collect {next := 1}).2
  return Inference.Pattern.scheme (sol.subst 0)

namespace Qualified

/-- Only take fresh, unannotated functions applying an installed
qualified name. Methods and callers shadowed by a formal are excluded. -/
def applied (ns : Namespace) (xs : List String) (e : Surface.Expr) : Bool := Id.run do
  let some ⟨(p, args), _⟩ := Classes.Adapter.spine e.val | return false
  if args.isEmpty || xs.contains p.root.val then return false
  let some ⟨k, _⟩ := (ns.resolve default (components p)).toOption | return false
  let some owner := ns.moduleAt (components p).dropLast | return false
  let d := owner.val.symbols.sources.lookup (k.dropLast ++ [Classes.Adapter.qualifiedTag (k.getLastD "")])
  return d.any (fun node => node matches .value .. | .spec ..)

/-- A nullary constructor row adds no bindings. Its final conjunct may
compare the result of a parameter with a constructor application.
Never move a test across a local binder. -/
def comparison (ns : Namespace) (xs : List String) : Nat → Surface.Expr → Option Surface.Expr
  | n+1, ⟨_, .paren e⟩ | n+1, ⟨_, .block e⟩ | n+1, ⟨_, .binop _ ⟨_, "&&"⟩ e⟩ => comparison ns xs n e
  | _+1, e@⟨_, .binop l op r⟩ => do
    guard (!xs.contains op.val && Classes.Adapter.overloaded ns [op.val])
    let (f, n) ← Datatype.Adapter.spine l.val
    let (c, m) ← Datatype.Adapter.spine r.val
    guard (n > 0 && f.rest.isEmpty && xs.contains f.root.val && m > 0 &&
      !xs.contains c.root.val && (ns.constructorAt (components c)).isSome)
    return e
  | _, _ => none

def rowTests (ns : Namespace) (xs : List String) (rows : Pattern.Expression.Rows) : List Surface.Expr :=
  rows.filterMap fun (p, body) => do
    let .app c [] := p.val | none
    guard (!xs.contains c.root.val && (ns.constructorAt (components c)).isSome)
    comparison ns xs 512 body

def formalNames (ps : List Surface.Pattern) : Option (List String) :=
  ps.mapM fun p => do
    let (y, none) ← simple p | none
    return y.val

def handles (s : Scope) (d : Surface.DeclNode) : Bool := Id.run do
  let .value (.plain _ b) := d | return false
  let some (x, rhs) := bindingRhs b | return false
  let (ps, body) := Annotation.formals rhs.val
  unless body matches .app _ ⟨_, .lit (.num ..)⟩ | .cases (some _) _ do return false
  if ps.isEmpty || !s.available x.val then return false
  let some xs := formalNames ps | return false
  match body with
  | .app f _ => return applied s.visible xs f
  | .cases (some scrut) rows =>
    let es := match scrut.val with | .tuple es => es | _ => [scrut]
    return (!es.isEmpty && es.all (applied s.visible xs)) || !(rowTests s.visible xs rows).isEmpty
  | _ => return false

/-- Resolve and instantiate the source-facing symbols in each local
scope. Retain those instances until the shared substitution is known. -/
abbrev Need := {n : Nat} → (TypeExpr 0 → Ty n) → Option (List (Classes.Requirement n))

def uses (w : World) (info : Inventory) (ns : Namespace)
    (B : Classes.Backend w.frag) (bs : Bindings 0) (e : Surface.Expr) (a : TypeExpr 0) : Collect 0 Need := do
  let some ⟨u, _⟩ := resolveExpr (Classes.Adapter.hintWorld w info.context) ns 512 (bs.map Prod.fst) e
    | failure
  let st ← get
  let g := Inference.generate (context bs) st.next u
  set (Pattern.Linker.Constraints.Shape.mk g.next ((g.type, a) :: g.constraints ++ st.equations))
  return fun decode => do
    let t ← (g.link (decode ∘ .var)).check (decode ∘ context bs) (decode a)
    B.requirements t

def propose (info : Inventory) (rhs : Surface.Expr) : Option Classes.Qualified := do
  let (ps, body) := Annotation.formals rhs.val
  let rs ← Classes.Adapter.load w info.context.factories
  let use := uses w info ns ⟨w.data, rs.val, 512⟩
  let collect : Collect 0 (List Need) := do
    let (ls, t) ← interfaceOf R ns ps
    let a ← fresh
    match body with
    | .app f ⟨_, .lit (.num ..)⟩ =>
      let need ← use ls f (arrow a t)
      let known : Need := fun decode => do
        guard (Classes.parameters ⟨_, decode a⟩).isEmpty
        return []
      return [need, known]
    | .cases (some e) rows =>
      let head ← use ls e a
      let rest ← rows.mapM fun (p,r) => do
        let ys ← visitWith R ns false (ls.map Prod.fst) p a
        guard (ys.map Prod.fst).Nodup
        use (ys ++ ls) r t
      return head :: rest
    | _ => failure
  let (refs, st) ← collect {next := 1}
  let sol ← general st
  let a : Inference.Pattern 0 := sol.subst 0
  let decode := fun (x : TypeExpr 0) => Inference.Pattern.decode Fin.elim0 (Inference.Pattern.quantify a.parameters)
    (x.subst sol.subst)
  let needs ← refs.mapM (fun (f : Need) => f decode)
  return ⟨a.scheme, Classes.Adapter.orderedRequirements needs.flatten.eraseDups⟩

/-- Fix the interface from *all* rows, including their fields. Recheck
each selected comparison at that interface using the installed names
and factories. Their residual requirements must suffice to check the
original match, including the rows outside this proposal. -/
def proposeRows (p : Sugar.Adapter.Profile) (w : World) (ns : Namespace)
    (info : Inventory) (rhs : Surface.Expr) : Option Classes.Qualified := do
  let (ps, .cases (some _) rows) := Annotation.formals rhs.val | none
  let tests := rowTests ns (← formalNames ps) rows
  guard (!tests.isEmpty)
  let sig ← Sugar.Adapter.proposeBinding p w ns rhs
  let rs ← Classes.Adapter.load w info.context.factories
  let B := Classes.Backend.mk w.data rs.val 512
  let needs ← tests.mapM fun test => do
    let e ← resolveExpr (Classes.Adapter.hintWorld w info.context) ns 512 [] (curry ps test)
    let sol ← Inference.infer Fin.elim0 e.val (some sig.body)
    guard sol.residuals.isEmpty
    let t ← (sol.link Ty.param fun _ => .bool).check Fin.elim0 sig.body
    B.requirements t
  return ⟨sig, Classes.Adapter.orderedRequirements needs.flatten.eraseDups⟩

open Classes.Adapter (binding replacement primary mixedValue inferredNote writeNotes)

def check (s : Scope) (d : Surface.Decl) (info : Inventory) (go : Classes.Adapter.CheckChildren w s.visible)
    (p? : Option Sugar.Adapter.Profile := none) :
    Check (Classes.Adapter.CheckedChange w s d info) :=
  match hb : binding d.val with
  | none => reject d.span "expected a named function"
  | some (x, rhs) => do
    let some q := propose R s.visible info rhs <|> p?.bind (proposeRows · w s.visible info rhs)
      | reject d.span "cannot determine the qualified function scheme"
    if ok : replacement s d.val = none ∧ info.spec s (primary s x) = none ∧
        ∀ i : Fin q.plain.arity, i.val ∈ Classes.parameters q.plain then
      mixedValue go none (.value x rhs _ q hb ok.1 (.inr ⟨ok.2.1, rfl, ok.2.2⟩))
    else reject d.span "incompatible qualified function scheme"

/-- Use the standard pattern views and class rule. Every installed
body is a checked child at its proposed dictionary telescope. -/
def hooks {t r} (p : Prepared t) (cls : Component (Classes.Adapter.rules t) r p.types)
    (i : Component p.syntaxRules r p.types)
    (views : Component p.viewRules r p.types → (w : World) → w.rules = some r →
      w.types = p.types → Views p w.frame) : Hooks (some r) p.types :=
  let eq₁ : p.viewRules.target = (Pattern.Linker.rulesWith p.patterns t p.types).target := rfl
  let owner := (Component.left eq₁).trans (p.casePart i)
  let inc := (Component.right eq₁).trans (p.casePart i)
  let resolve := fun w hr hd ns => p.patterns.resolver (views owner w hr hd) (Pattern.Linker.imports inc hr hd) ns []
  { plan := fun _ s d => if handles s d.val then some (Classes.Adapter.plan t s d 512) else none
    installKeys := fun w hr hd s d pub go =>
      if handles s d.val then some <| do
        let info := Classes.Adapter.inventory (cls.readNotes hr) s.visible
        let ⟨v, f, expected, note, cs, h, ok⟩ ← check (resolve w hr hd s.visible) s d info go (some p.sugar)
        if eq : expected = pub then
          let extra := inferredNote info s d note
          let ⟨u, ext, hu⟩ := writeNotes cls v (f.rules_eq.trans hr) note (extra.map Subtype.val)
          have decl : (Classes.Adapter.rules t).declarationStep w.frame s d pub u.frame cs :=
            hu.symm ▸ .mk w hr cls.notes f (extra := extra) (eq ▸ h)
          return Installation.step (f.comp ext) hr cs (cls.declarationStep _ _ _ _ _ _ decl) ok
        else reject d.span "unexpected qualified publication"
      else none
    propose := fun w hr hd ns e => do
      guard (conditionalLet (Annotation.formals e.val).2)
      proposeLet (resolve w hr hd ns) ns p.groups e }

end Qualified
end Silmaril.Logic.Lem.Standard.LocalMatch
